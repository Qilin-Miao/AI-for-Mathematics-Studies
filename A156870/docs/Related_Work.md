# Scope of the comparison

Qilin Miao · 15 December 2026

The result concerns unordered multisets with repetitions. Its distinguishing claims are a block criterion with arbitrary minimum denominator, an exact decomposition of the lost count, a lower bound for every jump, and a sharp stabilization threshold. The identity at shift two is formalized as a corollary.

| Record | Scope observed |
|---|---|
| [A156869](https://oeis.org/A156869) and [A156870](https://oeis.org/A156870) | Voß's shift question and the deletion of a denominator one in the comment by Adams-Watters. |
| [A280519](https://oeis.org/A280519) and [A280520](https://oeis.org/A280520) | Related counts for ordered and strictly increasing lists, respectively. |
| [PR #23929](https://github.com/lefttosolve2/open-math-agents/pull/23929) and [PR #30221](https://github.com/lefttosolve2/open-math-agents/pull/30221) | Statement of A156870 and the earlier Lean proof using addition of ones and a missing all-twos witness. The [platform record](https://lefttosolve.com/p/oeis-a156870) credits grp06. |
| [PR #28025](https://github.com/lefttosolve2/open-math-agents/pull/28025) and [PR #130064](https://github.com/lefttosolve2/open-math-agents/pull/130064) | Companion shift formalizations for A156869. |
| [PR #222723](https://github.com/lefttosolve2/open-math-agents/pull/222723) | The [specific file inspected](https://github.com/lefttosolve2/open-math-agents/blob/b6c88c3d9e2e73c6f101ad52f69762c09912b08a/proofs/oeis-a156870.lean) treats the original shift question. It does not contain the layer sum or the sharp threshold for the difference. |

The comparison used public GitHub issue and pull-request searches for the two OEIS identifiers, the [main-branch proof at the checker revision](https://github.com/lefttosolve2/open-math-agents/blob/66409c5c29f2e36244499da6889d72dce434b507/proofs/oeis-a156870.lean), the related formalizations, OEIS entries, and web searches for reciprocal-sum counting and stabilization. OEIS sequence searches for [1, 3, 17, 168, 3683](https://oeis.org/search?q=1%2C3%2C17%2C168%2C3683) and [1, 4, 21, 189, 3872](https://oeis.org/search?q=1%2C4%2C21%2C189%2C3872) returned no match at the time of inspection.

The comparison is limited to the material located. Equivalent results may occur under other terminology. No claim of priority, upstream acceptance of the extension or independent peer review is made.
