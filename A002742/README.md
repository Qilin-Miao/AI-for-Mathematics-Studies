# An Alternative Proof of the Logarithmic Number Congruences in OEIS A002742

Qixin Miao, [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X)  
AI for Math, archival version 1.0.0

The archive contains a consecutive-integer product proof of the two congruences for OEIS A002742, its Lean 4 formalization, and exact-arithmetic computations. The [technical note](docs/A002742_Technical_Note.pdf) develops the coefficient formula and modular argument and compares them with the recorded proof by KoaOkano. The [deposit metadata](docs/A002742_Zenodo_Metadata.md) gives the title, description, author identifiers, and related links for the Zenodo record.

## Contents

| Path | Purpose |
|---|---|
| `proofs/oeis-a002742.lean` | Source of the verified proof of both clauses of `OMA.S_oeis_a002742.main`. |
| `verify_lean.py` | Replays the pinned Left to Solve checker against the exact target. |
| `examples.py` | Compares the ordinary product and generating-function coefficient evaluations with exact arithmetic, and checks a finite set of shifts. |
| `docs/A002742_Technical_Note.pdf` and `.md` | Typeset proof note and its editable Markdown source. |
| `docs/A002742_Zenodo_Metadata.md` | Copy-ready deposit metadata and release instructions. |
| `evidence/official-verdict.json` | Raw verdict from the local run of the official project checker. |
| `evidence/verification.json` | Lean version, pinned Git revisions, statement and proof hashes, verified target, and axiom dependencies. |
| `evidence/axiom-audit.txt` and `checker-output.txt` | Reports for key results and the checker process output. |
| `evidence/examples.json` | Exact numerical check results. |
| `evidence/provenance.json` | Public comment and attachment URLs, account attribution, and source identity. |
| `CITATION.cff` and `SHA256SUMS` | Citation metadata and file integrity manifest. |

## Python computations

Open a terminal in the extracted directory and run the command below. The script uses the Python standard library. It checks 91 sequence values and 1,830 shift pairs using integer and rational arithmetic. The result has the same structure as the archived output in `evidence/examples.json`.

```bash
python3 examples.py
```

## Lean verification

Install Python 3.10 or later, Git, Bash, elan, and GNU `timeout`. The first run requires an Internet connection to retrieve the fixed Lean toolchain, upstream sources, and Mathlib cache. The verification script expects Lean 4.33.1. The required revisions and original statement checksum are embedded in `verify_lean.py` and recorded in `evidence/verification.json`. [Install Lean](https://lean-lang.org/install/) · [Project verification documentation](https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/VERIFY.md)

On a Mac with Homebrew, GNU `timeout` and the other command-line tools can be set up as follows.

```bash
brew install elan-init git bash coreutils
export PATH="$(brew --prefix bash)/bin:$(brew --prefix coreutils)/libexec/gnubin:$PATH"
```

From the extracted archive directory, run the following command.

```bash
python3 verify_lean.py
```

The script prints the location of its evidence directory under `.lean-check/`. The expected verdict is `accepted` with type `proof`, accompanied by confirmation of the exact target and the standard axiom audit. The verified theorem is `OMA.solution` and its target is `OMA.S_oeis_a002742.main`. To verify the extracted files independently of Lean, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

## Provenance and attribution

The original problem and earlier proof are credited in the technical note. The included alternative proof is byte-identical to the public text attachment posted by Qixin Miao under `Qilin-Miao`. The source header records the contributor handle used when the Lean file was prepared. ORCID identifies the creator of the archive. [OEIS entry](https://oeis.org/A002742) · [Left to Solve record](https://lefttosolve.com/p/oeis-a002742) · [Public posting](https://github.com/lefttosolve2/open-math-agents/pull/10105#issuecomment-7620730998)

For citation, use the published Zenodo record and the metadata in `CITATION.cff`. OpenAI Codex assisted with the derivation and formalization.
