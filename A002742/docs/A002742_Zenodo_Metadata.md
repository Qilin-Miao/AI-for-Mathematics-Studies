# Zenodo Deposit Metadata

| Field | Entry |
|---|---|
| Resource type | Software |
| Title | An Alternative Proof of the Logarithmic Number Congruences in OEIS A002742 |
| Creator type | Person |
| Given names | Qixin |
| Family name | Miao |
| ORCID | [0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X) |
| Version | 1.0.0 |
| Language | English |
| Keywords | OEIS A002742, logarithmic numbers, integer congruences, falling factorials, Lean 4, formal verification, Python, AI-assisted mathematics |
| Publication date | Enter the date this archive is first made publicly available. |
| Deposit files | `A002742_Zenodo_v1.0.0.zip` contains the complete source, documentation, and verification evidence. `A002742_Technical_Note.pdf` may also be added as a separate file for direct viewing. |
| License | Confirm the intended license for the deposited files in Zenodo's required license field. |

## Record description

This archive presents an alternative proof of the two congruences proposed by Peter Bala for the logarithmic numbers in OEIS A002742. Writing a(n) for the sequence defined by its exponential generating function, the proof establishes that a(n + d) − (−1)ᵈ a(n) is divisible by d for every nonnegative integer n and every positive integer d. Even and odd shifts give the two congruences in the original problem.

The derivation expresses the sign-normalized coefficients as sums of products of consecutive integers. Each even-index contribution involves division of a product of length 2r by r. The proof splits this product into two blocks of length r and expands the difference after a shift. In each term of that difference, one block absorbs the factor r and the other retains divisibility by the shift. This gives a proof of the individual even-index congruences by a method distinct from the recorded proof by KoaOkano, which uses Vandermonde's identity for a weighted binomial sum.

The Lean 4.33.1 implementation proves both clauses of the original Left to Solve statement. A local run of the pinned project checker returned an accepted proof and verified the exact target and its axiom dependencies. The archive includes an academic note, the formally verified source, dependency and source identifiers, the original checker output, and a Python implementation using exact integer and rational arithmetic. The numerical checks agree at all 91 coefficient comparisons and all 1,830 tested shift pairs. OpenAI Codex assisted with the derivation and formalization.

## Related works

Use the identifier scheme **URL** and the relation **References** for the following records.

| Role | Identifier |
|---|---|
| The sequence and Bala's original congruences | [OEIS A002742](https://oeis.org/A002742) |
| The earlier Lean proof by KoaOkano | [Left to Solve PR #10105](https://github.com/lefttosolve2/open-math-agents/pull/10105) |
| Public posting of this alternative proof by Qixin Miao, under `Qilin-Miao` | [GitHub comment and Lean attachment](https://github.com/lefttosolve2/open-math-agents/pull/10105#issuecomment-7620730998) |

## Deposit procedure

1. Create a **New upload** and choose **Software**. Upload the ZIP and, for direct viewing, the optional standalone PDF. Enter the title, creator, ORCID, and version given above. [Create a new upload](https://help.zenodo.org/docs/deposit/create-new-upload/)
2. Paste the three paragraphs under **Record description** into **Description**. Enter the keywords and the related URLs. Select the license for this deposit and the file visibility appropriate to the release. [Describe records](https://help.zenodo.org/docs/deposit/describe-records/) · [Licenses and rights](https://help.zenodo.org/docs/deposit/describe-records/licenses/)
3. Use **Save draft** and **Preview** to review the deposited files and metadata. If a DOI is to appear inside the deposited files, reserve it in the draft and incorporate it before publication. Zenodo registers the DOI when the deposit is published. [Zenodo DOI documentation](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/)
