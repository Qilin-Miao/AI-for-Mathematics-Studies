# AI for Mathematics

**Qilin Miao** · [GitHub profile](https://github.com/Qilin-Miao)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25689679.svg)](https://doi.org/10.5281/zenodo.25689679)

This collection presents AI-assisted proofs in elementary number theory. Each project includes a mathematical note, Lean 4 source, executable Python examples and local verification records.

## Projects

| OEIS | Contribution | Result | Files |
| --- | --- | --- | --- |
| [A002742](A002742/) | `Alternative Proof` | Congruences for logarithmic numbers via products of consecutive integers | [Lean](A002742/proofs/oeis-a002742.lean) · [Note](A002742/docs/A002742_Technical_Note.pdf) |
| [A096127](A096127/) | `Generalization` | Sharp bounds for powers of $n!$ dividing $(n^r)!$ in every degree $r\ge 2$ | [Lean](A096127/proofs/A096127Mathlib.lean) · [Note](A096127/docs/A096127_Technical_Note.pdf) |
| [A156870](A156870/) | `Generalization` | Exact stabilization of backward differences in the reciprocal-sum triangle | [Lean](A156870/proofs/A156870Mathlib.lean) · [Note](A156870/docs/A156870_Technical_Note.pdf) |

## Reproducing the results

Open a project folder and follow its README. Run `python3 examples.py` for exact numerical checks and `python3 verify_lean.py` to reproduce the pinned project check. The scripts use Python 3.10 or later. The formal proofs use Lean 4.33.1.

The project checker verifies the original statements locally. For A096127, the results in arbitrary degree also compile independently in [Mathlib](A096127/proofs/A096127Mathlib.lean). The [axiom report](A096127/evidence/mathlib-only-axioms.txt) covers all 18 mathematical declarations.

For A156870 the [Mathlib-only formalization](A156870/proofs/A156870Mathlib.lean) checks 31 theorems, including the exact growth threshold and the two-step identity. The [axiom report](A156870/evidence/mathlib-only-axioms.txt) records their dependencies. The [original discussion](https://github.com/lefttosolve2/open-math-agents/pull/30221) concerns the shift question.

## Public discussions

- [A002742 · Logarithmic number congruences](https://github.com/lefttosolve2/open-math-agents/pull/10105#issuecomment-7620730998)
- [A096127 · Sharp factorial divisibility bounds](https://github.com/lefttosolve2/open-math-agents/pull/9260#issuecomment-7738096243)
- [A156870 · Sharp stabilization of backward differences](https://github.com/lefttosolve2/open-math-agents/pull/30221#issuecomment-7774931206)
## Acknowledgments

The mathematical notes identify the earlier results and their authors. OpenAI Codex assisted with the derivations, formalizations and computational checks.

## Research archive

The collection of nine mathematical studies, including Lean 4
formalizations, Python implementations and verification records,
is archived on Zenodo.

**Miao, Q., & Miao, Q. (2026).**
*AI for Mathematics — 9 Formal Proofs and Computational
Experiments on Integer Sequences with Lean 4 and Python.*
Zenodo.

[https://doi.org/10.5281/zenodo.25689679](https://doi.org/10.5281/zenodo.25689679)
