# Sharp Stabilization of Backward Differences in the Reciprocal-Sum Triangle

Qilin Miao · OEIS A156869 and A156870 · Version 1.0.0

## Abstract

Let $T(L,k)$ count nondecreasing lists of $L$ positive integers whose reciprocals sum to $k$. We determine the exact stabilization index of $T(2n,n)-T(2n-r,n-r)$ for every fixed positive shift $r$. The difference increases strictly at each admissible $n<2(r-1)$ and remains constant thereafter. An exact decomposition into counts with minimum denominator two gives the limiting value. The proof uses a sharp criterion for adding a block of equal denominators under an arbitrary positive lower bound. The formalization includes the two-step identity $T(2n,n)-T(2n-2,n-2)=4$ for every $n\ge3$.

## 1. Definitions and statement

For integers $b\ge1$ and $L,k\ge0$, let $C_b(L,k)$ count multisets of $L$ integers $d\ge b$ with $\sum_d 1/d=k$, with multiplicities. Write $T=C_1$ and allow the empty multiset, so $C_b(0,0)=1$. For $1\le r<n$ define

$$
D_r(n)=T(2n,n)-T(2n-r,n-r),\qquad
P_r=\sum_{j=0}^{r-1}C_2(3j,j).
$$

**Theorem.** The following statements hold throughout this domain.

$$
D_r(n)=\sum_{j=0}^{r-1} C_2(2n-j,n-j)\ge r.
$$

$$
D_r(n+1)-D_r(n)\ge\max\{0,r-1-\lfloor n/2\rfloor\}.
$$

$$
D_r(n+1)>D_r(n)\quad\Longleftrightarrow\quad n<2(r-1).
$$

$$
D_r(n)=P_r\quad\Longleftrightarrow\quad n\ge2(r-1).
$$

Thus the first admissible index attaining $P_r$ is $\max\{r+1,2(r-1)\}$. This domain restriction matters when the mathematical threshold precedes the first entry of the OEIS triangle.

## 2. The counting principle

**Finiteness.** Allow a rational target $q$. At positive length a solution forces $q>0$. Its least denominator is at most $L/q$, since otherwise the entire sum would be less than $q$. Removing a least denominator leaves the rational target $q-1/d$ at length $L-1$. Induction from the empty multiset proves finiteness.

**Feasibility.** For $k>0$ and $L\ge bk$, begin with $bk$ copies of $b$. Replacing one denominator $x$ by $x+1$ and $x(x+1)$ preserves the sum and increases the length by one, because

$$
\frac1x=\frac1{x+1}+\frac1{x(x+1)}.
$$

Both new denominators respect the lower bound. This constructs every required length.

**Block criterion.** For $b\ge1$ and $L,k\ge0$,

$$
C_b(L+b,k+1)\ge C_b(L,k),
\qquad
C_b(L+b,k+1)=C_b(L,k)\iff L\le(b+1)k.
$$

Adding $b$ copies of $b$ gives an injection. Suppose $L\le(b+1)k$. At an intermediate stage with $1\le i\le b$, the length is $L+i$ and the target is $k+i/b$. If no denominator equals $b$, then

$$
(b+1)k+i+i/b\le L+i,
$$

a contradiction. Remove a copy of $b$ and repeat until $i=0$. This inverts the injection. Conversely, $L>(b+1)k$ implies $L+b\ge(b+1)(k+1)$. Feasibility with lower bound $b+1$ produces a target multiset outside the image. Finiteness makes the inequality strict.

## 3. Exact layers and the transition

Partition a multiset counted by $T(L+1,k+1)$ according to the presence of a one. Removing a single one is a bijection from the first part to the multisets counted by $T(L,k)$. The other part contributes $C_2(L+1,k+1)$. Thus

$$
T(L+1,k+1)=T(L,k)+C_2(L+1,k+1).
$$

Telescoping gives the first formula. Layer $j$ is feasible because $2(n-j)\le 2n-j$ and $n-j>0$. Hence every term contributes at least one.

Increasing $n$ by one adds two slots and one unit of reciprocal sum in each layer. Apply the block criterion with $b=2$, $L=2n-j$ and $k=n-j$. Equality holds precisely when $2n-j\le3(n-j)$, or $n\ge2j$. Otherwise the layer increases by at least one. The increasing layers have $\lfloor n/2\rfloor<j<r$, which gives the asserted jump bound.

The last layer to stabilize has $j=r-1$. Evaluation of each layer at $n=2j$ yields $C_2(3j,j)$, including the empty case $j=0$. Strict increase below the last threshold excludes any earlier attainment of $P_r$. This proves all four assertions.

## 4. A closed form and numerical examples

For $r=2$, the stable value is $1+C_2(3,1)$. If $2\le x\le y\le z$ and $1/x+1/y+1/z=1$, then $x\le3$. For $x=3$ all three terms must be equal. For $x=2$, one has $3\le y\le4$. The full list is $(2,3,6)$, $(2,4,4)$ and $(3,3,3)$. Thus $D_2(n)=4$ throughout the admissible range. Lean checks this classification in `three_terms` and `gap_two`.

| Shift $r$ | First admissible $n$ | First stable $n$ | Earlier values in order | $P_r$ |
|---|---:|---:|---|---:|
| 1 | 2 | 2 | None | 1 |
| 2 | 3 | 3 | None | 4 |
| 3 | 4 | 4 | None | 21 |
| 4 | 5 | 6 | 186 | 189 |
| 5 | 6 | 8 | 3851, 3869 | 3872 |

The table uses exact Python enumeration. The numerical entries for $r=3,4,5$ are computational evaluations. The general threshold and the sum for every $P_r$ are proved in Lean.

## 5. Relation to earlier work

Jens Voß formulated the shift question in OEIS A156869 and A156870. Franklin T. Adams-Watters recorded the role of deleting a one. The formalization in PR #30221 by grp06 uses addition of ones and the all-twos witness to distinguish negative shifts. The present argument retains every omitted class, proves a block criterion for all lower bounds, and identifies the exact threshold for the entire difference. These comparisons describe the scope of the extension. They do not establish publication priority.

The project check applies to the registered OEIS shift statement. The Mathlib-only version checks the additional results independently. See the [verification record](../evidence/verification.json) and [standalone audit](../evidence/mathlib-only-axioms.txt). OpenAI Codex assisted with the derivation, formalization, computations and exposition.

## References

1. J. Voß, [OEIS A156869](https://oeis.org/A156869), 2009, including the comment of F. T. Adams-Watters.
2. J. Voß, [OEIS A156870](https://oeis.org/A156870), 2009.
3. grp06, [Open Math Agents PR #30221](https://github.com/lefttosolve2/open-math-agents/pull/30221), 2026. [Platform record](https://lefttosolve.com/p/oeis-a156870).
4. [Related A156869 proof](https://github.com/lefttosolve2/open-math-agents/pull/28025) and [shorter formalization](https://github.com/lefttosolve2/open-math-agents/pull/130064).
