# Author: Qilin Miao
"""Rebuild the A096127 proof and audit the power-index theorems on macOS or Linux."""

import argparse
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
PROOF = Path("proofs/oeis-a096127.lean")
STATEMENT = "statements/oeis-a096127.lean"
OMA_COMMIT = "d57003722e57f0690e4d3c7b8617b71f323bbe94"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
STATEMENT_SHA256 = "614d1f1170dab713381a531a5918d355cb7475056c36fa6684729cbc400f58a1"
OMA_FILES = (
    "tools/check.sh", "tools/lint.py", "tools/oma_guard.lean", "tools/oma_stage.lean",
    "tools/oma_audit.lean", "data/catalog.json", "data/extra.json", "data/extra2.json",
    "data/extra3.json.gz", "data/placeholders.json", STATEMENT,
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLARATIONS = (
    "A096127.geometric_identity",
    "A096127.superadditive",
    "A096127.copies",
    "A096127.multiple",
    "A096127.quotient",
    "A096127.small",
    "A096127.scale",
    "A096127.mixed",
    "A096127.lower",
    "A096127.sharp_scale",
    "A096127.tight",
    "A096127.exact_of_tight",
    "A096127.prime_exact",
    "A096127.gap",
    "A096127.characterization",
    "A096127.twice_prime_power",
    "A096127.sharp_beyond",
    "A096127.cubic",
    "OMA.solution",
)


def run(args, cwd, *, capture=False):
    result = subprocess.run(args, cwd=cwd, text=True, check=True, capture_output=capture)
    return result.stdout.strip() if capture else None


def checkout(path, url, revision, files=()):
    if not path.exists():
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            source = Path(temp) / "checkout"
            source.mkdir()
            run(["git", "init", "-q"], source)
            run(["git", "remote", "add", "origin", url], source)
            options = []
            if files:
                run(["git", "sparse-checkout", "init", "--no-cone"], source)
                run(["git", "sparse-checkout", "set", "--no-cone", *[f"/{file}" for file in files]], source)
                options = ["--filter=blob:none"]
            run(["git", "fetch", "-q", "--depth=1", *options, "origin", revision], source)
            run(["git", "checkout", "-q", "--detach", "FETCH_HEAD"], source)
            source.rename(path)
    if run(["git", "rev-parse", "HEAD"], path, capture=True) != revision:
        raise ValueError(f"Unexpected revision at {path}. Use a fresh --work-dir.")


def dependencies(log, name):
    report = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]$", log, re.M)
    if report:
        axioms = {item.strip() for item in report.group(1).split(",") if item.strip()}
    elif f"'{name}' does not depend on any axioms" in log.splitlines():
        axioms = set()
    else:
        raise ValueError(f"Missing axiom report for {name}")
    if axioms - ALLOWED_AXIOMS:
        raise ValueError(f"Unexpected dependencies of {name}: {sorted(axioms)}")
    return sorted(axioms)


def direct_audit(fc, out, source):
    combined = out / "Audit.lean"
    commands = "".join(f"#print axioms {name}\n" for name in DECLARATIONS)
    combined.write_bytes(source + b"\n" + commands.encode("utf-8"))
    proc = subprocess.run(
        ["timeout", "1800", "lake", "env", "lean", "-DwarningAsError=true",
         "-DautoImplicit=false", str(combined)], cwd=fc, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (out / "axiom-audit.txt").write_text(proc.stdout, encoding="utf-8")
    print(proc.stdout, end="")
    proc.check_returncode()
    return {name: dependencies(proc.stdout, name) for name in DECLARATIONS}


def verify(work, cached=False):
    oma = work / "open-math-agents"
    fc = work / "formal-conjectures"
    checkout(oma, "https://github.com/lefttosolve2/open-math-agents.git", OMA_COMMIT, OMA_FILES)
    checkout(fc, "https://github.com/google-deepmind/formal-conjectures.git", FC_COMMIT)
    run(["git", "diff", "--quiet", "HEAD", "--", *OMA_FILES], oma)
    run(["git", "diff", "--quiet", "HEAD", "--", "lean-toolchain", "lake-manifest.json"], fc)
    if sha256((oma / STATEMENT).read_bytes()).hexdigest() != STATEMENT_SHA256:
        raise ValueError("The exact platform statement does not match the pinned checksum.")
    version = run(["lean", "--version"], fc, capture=True)
    if "version 4.33.1," not in version:
        raise ValueError(f"Expected Lean 4.33.1, found {version}")
    if not cached:
        run(["lake", "exe", "cache", "get", "Mathlib"], fc)
    packages = json.loads((fc / "lake-manifest.json").read_text())["packages"]
    for pkg in packages:
        actual = run(["git", "rev-parse", "HEAD"], fc / ".lake/packages" / pkg["name"], capture=True)
        if actual != pkg["rev"] or (pkg["name"] == "mathlib" and actual != MATHLIB_COMMIT):
            raise ValueError(f"Unexpected revision for {pkg['name']}")

    out = Path(tempfile.mkdtemp(prefix="result-", dir=work))
    print(f"Evidence directory: {out}", flush=True)
    candidate = (ROOT / PROOF).read_bytes()
    (oma / PROOF).parent.mkdir(exist_ok=True)
    (oma / PROOF).write_bytes(candidate)
    verdict = out / "official-verdict.json"
    proc = subprocess.run(
        ["bash", "tools/check.sh", str(PROOF), str(verdict)], cwd=oma,
        env=dict(os.environ, OMA_FC=str(fc)), text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (out / "checker-output.txt").write_text(proc.stdout, encoding="utf-8")
    print(proc.stdout, end="")
    proc.check_returncode()
    info = json.loads(verdict.read_text())
    if (info.get("verdict"), info.get("type"), info.get("polarity"), info.get("theorem")) != (
        "accepted", "proof", "proof", "OMA.solution",
    ):
        raise ValueError(f"Unexpected checker result. See {verdict}")
    if str(info.get("target", "")).removeprefix("type_of% @") != "OMA.S_oeis_a096127.main":
        raise ValueError(f"Unexpected proof target. See {verdict}")
    log = info.get("log", "")
    axioms = dependencies(log, "OMA.solution")
    if "OMA guard: ok" not in log.splitlines() or not info.get("ok") or info.get("errors"):
        raise ValueError(f"Invalid target guard or checker errors. See {verdict}")
    audited = direct_audit(fc, out, candidate)
    if audited["OMA.solution"] != axioms:
        raise ValueError("The checker and the direct audit disagree on OMA.solution.")

    record = {
        "proof": str(PROOF), "proof_sha256": sha256(candidate).hexdigest(),
        "statement": STATEMENT, "statement_sha256": STATEMENT_SHA256,
        "lean": version, "mathlib_commit": MATHLIB_COMMIT,
        "open_math_agents_commit": OMA_COMMIT, "formal_conjectures_commit": FC_COMMIT,
        "target": "OMA.S_oeis_a096127.main", "theorem": "OMA.solution",
        "verdict": info["verdict"], "type": info["type"], "polarity": info["polarity"],
        "axioms": axioms, "checker_exit_status": proc.returncode,
        "direct_audit": audited,
    }
    (out / "verification.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(log)
    print(f"Accepted as a proof of {record['target']}. Evidence: {out}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, default=ROOT / ".lean-check")
    parser.add_argument("--cached", action="store_true", help="Use an existing Mathlib build cache.")
    args = parser.parse_args()
    missing = [name for name in ("git", "lean", "lake", "bash", "timeout") if not shutil.which(name)]
    if missing:
        parser.error("Missing " + ", ".join(missing) + ". See README.md.")
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    with (work / "verify.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        verify(work, args.cached)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
