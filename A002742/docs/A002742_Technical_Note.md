# An Alternative Proof of the Logarithmic Number Congruences in OEIS A002742

**A decomposition into products of consecutive integers, formalized in Lean 4**  
Qixin Miao, [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X)

## Abstract

Peter Bala's two congruences for the logarithmic numbers follow from a signed shift relation. We derive it by expressing the coefficients as sums of products of consecutive integers. For even indices, the decomposition into two equal blocks absorbs a denominator while retaining divisibility by the shift. Lean 4 verifies both clauses of the original Left to Solve statement. The archive provides the proof, checker output, and exact-arithmetic computations.

## 1. Statement and coefficient formula

The sequence of logarithmic numbers in OEIS A002742 has exponential generating function $G(t)e^{-t}$ \[1\].

$$G(t)=\frac{2t}{1-t^2}+\log(1-t^2),\qquad a_n=n![t^n]\bigl(G(t)e^{-t}\bigr).$$

Here $[t^n]$ denotes coefficient extraction. The OEIS sequence begins at $n=1$, and the generating function also defines $a_0=0$.

**Theorem.** For integers $n\ge0$ and $d\ge1$, the logarithmic numbers satisfy

$$a_{n+d}\equiv(-1)^d a_n\pmod d.$$

### Products of consecutive integers

For an integer $x$ and $j\ge0$, let $F_j(x)=\prod_{i=0}^{j-1}(x-i)$, with $F_0(x)=1$. Write $g_j=[t^j]G(t)$. Expansion gives $g_0=0$, $g_j=2$ for odd $j$, and $g_{2r}=-1/r$ for $r\ge1$. The coefficient formula for a product of formal power series gives

$$a_n=\sum_{j=0}^{n}(-1)^{n-j}F_j(n)g_j,$$

because $F_j(n)=n!/(n-j)!$ for $j\le n$. Set $b_n=(-1)^{n+1}a_n$. After substitution of $g_j$, the odd terms of $b_n$ become $2F_j(n)$ and the even terms become $F_{2r}(n)/r$.

## 2. Congruence from a product decomposition

### Divisibility of the product differences

For integers $x,d$ and $j\ge0$, each factor of $F_j(x+d)$ differs by $d$ from the corresponding factor of $F_j(x)$. The difference of the products is therefore an integer multiple of $d$. Consequently the shift preserves the congruence of the odd-index summands.

For the even-index summand, split the product into two blocks of length $r\ge1$. Put

$$A=F_r(x),\qquad B=F_r(x-r),\qquad A'=F_r(x+d),\qquad B'=F_r(x+d-r).$$

Then $F_{2r}(x)=AB$ and $F_{2r}(x+d)=A'B'$. Each block contains $r$ consecutive integers, so it contains a multiple of $r$. In particular, $F_{2r}(x)/r$ is an integer. Subtract the two products and distribute the denominator as follows.

$$\frac{F_{2r}(x+d)-F_{2r}(x)}{r}
 = \frac{B'}{r}(A'-A)+\frac{A}{r}(B'-B).$$

The quotient $B'/r$ is an integer in the first summand, and $A/r$ is an integer in the second. The differences $A'-A$ and $B'-B$ are multiples of $d$. Both summands are therefore multiples of $d$. The argument applies to all integer inputs $x$ and includes shifts $d$ that share a factor with $r$.

For example, at $x=5$, $r=2$, and $d=2$, the two products divided by $r$ are $F_4(5)/2=60$ and $F_4(7)/2=420$. The decomposition gives the difference as $10\cdot22+10\cdot14=360$, which is a multiple of 2.

### Summation and restoration of the sign

For nonnegative $n$ and $j>n$, the factor indexed by $i=n$ in $F_j(n)$ vanishes. We may therefore extend the sum for $b_n$ to the same upper index $n+d$ as that for $b_{n+d}$. The differences of the corresponding odd and even terms are multiples of $d$, and all summands are integers. Hence $b_{n+d}\equiv b_n\pmod d$. Substitution of $b_n=(-1)^{n+1}a_n$ gives the signed shift relation.

For $d=2k$, this gives $2k\mid a_{n+2k}-a_n$. For $d=2k+1$, it gives $2k+1\mid a_{n+2k+1}+a_n$. The platform statement asserts these two specializations for $k,n\ge1$.

## 3. Relation to the recorded proof and numerical checks

### The arithmetic step in the two arguments

The proof recorded by KoaOkano in PR #10105 also begins with the sign-normalized coefficients. It writes $b_n$ as a weighted sum of $\binom{n}{j}$, with weight $2j!$ at odd indices and $2(j-1)!$ at positive even indices. It expands $\binom{n+d}{j}$ by Vandermonde's identity. For nonzero shift index $i$, the weight supplies a factor of $i$, and the identity

$$i\binom di=d\binom{d-1}{i-1}$$

supplies the factor of $d$. The modular sum consequently retains the term with $i=0$ \[2\].

The present proof treats each summand as a product of consecutive integers. The identity in Section 2 exposes two addends in the difference of the even summands, each with one full block available for division by $r$. Thus it proves an integer-input congruence for the individual function $x\mapsto F_{2r}(x)/r$. This is the arithmetic component formalized as `A002742Blocks.evenTerm_shift`. Both arguments prove the same published pair of congruences.

### Exact-arithmetic computations

The Python script evaluates the sign-normalized sum by updating $F_j(n)=F_{j-1}(n)(n-j+1)$ and uses integer division for the even contribution after checking the remainder. A second implementation computes $n![t^n](G(t)e^{-t})$ by coefficient convolution with rational arithmetic. The two evaluations are compared for each $0\le n\le90$. Using the resulting sequence, the script checks the signed relation for every pair in the specified range.

| Check | Domain | Cases | Disagreements |
|---|---|---:|---:|
| Coefficient formula | $0\le n\le90$ | 91 | 0 |
| Signed shift | $0\le n\le60$, $1\le d\le30$ | 1,830 | 0 |

For instance, $a_1=2$, $a_3=24$, and $a_4=-80$. The cases $(n,d)=(1,2)$ and $(1,3)$ give $a_3-a_1=22$ and $a_4+a_1=-78$, respectively. These finite checks accompany the general proof.

## 4. Formal verification and provenance

| Lean declaration | Content |
|---|---|
| `A002742Blocks.evenTerm_shift` | Divisibility of the difference of the even-index quotients for integer inputs and shifts. |
| `A002742Blocks.shift` | The signed shift relation expressed as an equality with an integer witness. |
| `OMA.solution` | Both clauses of the exact platform target `OMA.S_oeis_a002742.main`. |

The official project checker, run locally with Lean 4.33.1 and pinned Mathlib, returned `accepted` with type `proof`. The target guard confirmed the original statement, and the audit reported only `propext`, `Classical.choice`, and `Quot.sound` as dependencies of `OMA.solution`. The archive contains the checker verdict, the axiom reports, and the source and environment identifiers. The proof file agrees byte for byte with the publicly posted Lean attachment \[3, 4\].

From the archive root, `python3 examples.py` reproduces the numerical checks. After installing the tools listed in `README.md`, `python3 verify_lean.py` retrieves the pinned checker and dependencies and verifies the exact target. Both commands can be run on the source distribution.

### Acknowledgment

OpenAI Codex assisted with the derivation, implementation, and preparation of the note.

### References

1. The On-Line Encyclopedia of Integer Sequences. A002742, *Logarithmic numbers*. See Peter Bala's congruences dated 6 September 2022. [OEIS entry](https://oeis.org/A002742)
2. KoaOkano. Lean proof of A002742, Left to Solve, PR #10105, 28 November 2026. [Recorded proof source](https://github.com/KoaOkano/open-math-agents/blob/14f6d71f568bfe0b15f86123b2abd0d2289007ae/proofs/oeis-a002742.lean#L58-L90)
3. Miao, Q. Alternative proof and Lean attachment, posted as `Qilin-Miao`, 11 December 2026. [Public GitHub comment](https://github.com/lefttosolve2/open-math-agents/pull/10105#issuecomment-7620730998)
4. Left to Solve. Exact statement and verification procedure for A002742. [Problem and recorded solution](https://lefttosolve.com/p/oeis-a002742) · [Pinned checker documentation](https://github.com/lefttosolve2/open-math-agents/blob/d57003722e57f0690e4d3c7b8617b71f323bbe94/VERIFY.md)
