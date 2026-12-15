# Suggested metadata for an individual research software record

| Field | Value |
|---|---|
| Title | Sharp Bounds for Powers of n! Dividing (n^r)! |
| Resource type | Software |
| Creator | Miao, Qixin |
| ORCID | https://orcid.org/0009-0003-8664-632X |
| Version | 1.0.0 |
| Language | English |
| Keywords | factorial divisibility, prime powers, valuations, OEIS A096127, Lean 4, Mathlib, AI-assisted mathematics |

## Description

For integers n and r at least two, let K_r(n) be the greatest k for which (n!)^k divides (n^r)!. This contribution extends the square-index question in OEIS A096127 to all integer degrees r at least two. The maximum equals the sum of the first r powers of n, starting with 1, exactly when n is a prime power. For all other n the maximum is at least the sum of 2^j times n^(r−1−j) over j from 0 to r−1. This second bound is attained whenever n equals twice a positive power of a prime greater than 2^r.

The proof establishes a mixed factorial divisibility relation by induction on the quotient in division by a prime. The archive provides a mathematical note, a Lean 4 proof using Mathlib alone, a version for the registered square-index statement, verification records, and Python programs for exact arithmetic checks. The local project verdict applies to the original statement. Lean separately checks the generalization. OpenAI Codex assisted with the derivation, implementation and exposition.

## Related work

- [OEIS A096127](https://oeis.org/A096127)
- [Earlier formal proof of the square case](https://github.com/lefttosolve2/open-math-agents/pull/9260)
- [Biconditional for the square case](https://www.trureturing.org/research/oeis-a096127-factorial-square-divisibility-prime-power/)

The publication date, license, persistent identifier and public repository link should reflect the actual release.
