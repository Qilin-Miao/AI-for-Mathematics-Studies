# A096127 · Sharp bounds for factorial divisibility

Qixin Miao · [ORCID](https://orcid.org/0009-0003-8664-632X) · Generalization · Lean 4.33.1

How many copies of $n!$ divide $(n^r)!$? For $n,r\ge2$, let $K_r(n)$ denote the largest admissible exponent. [OEIS A096127](https://oeis.org/A096127) asks about $r=2$. The following thresholds hold in every degree.

| Input | Conclusion |
|---|---|
| $n$ a prime power | $K_r(n)=1+n+\cdots+n^{r-1}$ |
| $n$ with at least two distinct prime factors | $K_r(n)\ge\sum_{j=0}^{r-1}2^j n^{r-1-j}$ |
| $n=2p^e$, $p$ prime, $e\ge1$, $p>2^r$ | Equality holds in the second row |

The second row gives a sharp lower bound. In degree three, $K_3(22)=532$ attains it, whereas $K_3(15)=279$ exceeds the bound 259. The proof uses a factorial valuation inequality with an arbitrary multiplier. It also proves the converse of the first row and exhibits arbitrarily large equality cases in the second.

[Read the proof (PDF)](docs/A096127_Technical_Note.pdf) · [Full mathematical note](docs/A096127_Technical_Note.md) · [Mathlib source](proofs/A096127Mathlib.lean) · [Project source](proofs/oeis-a096127.lean) · [Axiom audit](evidence/axiom-audit.txt)

## Relation to the square case

The [platform record](https://lefttosolve.com/p/oeis-a096127) credits [ecirak42](https://github.com/lefttosolve2/open-math-agents/pull/9260) for the registered square-index implication. [Earlier work](https://www.trureturing.org/research/oeis-a096127-factorial-square-divisibility-prime-power/) includes the biconditional in degree two. The contribution presented here concerns all degrees, the second threshold and its equality family. The mathematical note compares the arguments and links the sources.

## Numerical checks

Use Python 3.10 or later. The scripts use the standard library. Run from this directory.

```bash
python3 examples.py
python3 examples.py --case 22 3
python3 examples.py --case 15 3
```

The survey evaluates 3,493 pairs, checks 45 small cases by direct factorial division, and checks the sharp valuation family in 42 cases. See [examples.json](evidence/examples.json). For a separate comparison download [the OEIS table by Amiram Eldar](https://oeis.org/A096127/b096127.txt) to this directory as `b096127.txt` and run `python3 compare_oeis.py b096127.txt`. The [recorded comparison](evidence/oeis-comparison.json) covers 4,999 values. The upstream data file is external.

## Formal verification

1. **Mathlib only.** Copy [A096127Mathlib.lean](proofs/A096127Mathlib.lean) to a Lean 4.33.1 project with Mathlib already installed at revision `0df444a360eaa60ab8c11dca51a86af692955474`. From that project root run `lake env lean -DwarningAsError=true -DautoImplicit=false A096127Mathlib.lean`. The file contains the complete mathematical proof and 18 axiom queries, with no OMA import. See [output](evidence/mathlib-only-axioms.txt).
2. **Project check.** [oeis-a096127.lean](proofs/oeis-a096127.lean) adds the project import and a proof of the registered statement. Compile the two versions separately because they share the same declarations. For a complete replay use Linux or macOS with Git, Python 3.10+, GNU Bash, GNU timeout, [elan](https://lean-lang.org/install/), network access and several GB of free space. On macOS with Homebrew, run `brew install bash coreutils` and `export PATH="$(brew --prefix bash)/bin:$(brew --prefix coreutils)/libexec/gnubin:$PATH"` first.

```bash
elan toolchain install leanprover/lean4:v4.33.1
python3 verify_lean.py
```

The verifier fetches pinned revisions, checks the statement hash, runs the project checker and separately audits 19 declarations including `OMA.solution`. The first run uses a dedicated `.lean-check` directory. Use `--cached` only when its Mathlib cache is already installed. On success compare [verification.json](evidence/verification.json), [checker verdict](evidence/official-verdict.json) and [audit](evidence/axiom-audit.txt). Timings and audit tokens vary. The verdict concerns the local check of the original square-index statement. The additional results are checked directly in Lean.

Verify the unmodified archive with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. GitHub web editing may change line endings. Use the source files from the distribution for byte-level checks.

OpenAI Codex assisted with the derivation, formalization, numerical checks, and exposition.
