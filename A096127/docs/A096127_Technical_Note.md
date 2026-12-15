# Sharp bounds for powers of n! dividing (nʳ)!

Qixin Miao · [ORCID 0009-0003-8664-632X](https://orcid.org/0009-0003-8664-632X) · OEIS A096127 · Version 1.0.0

## 1. The question and the result

For integers $n,r\ge 2$, put

$$
K_r(n)=\max\{k\in\mathbb N:(n!)^k\mid(n^r)!\},\qquad
H_r(n,c)=\sum_{j=0}^{r-1} n^{r-1-j}c^j.
$$

The maximum exists since $n!>1$. We use $H_0=0$ and $H_{r+1}=n^r+cH_r$. The sum definition also applies when $n=c$. A prime power means $p^e$ with $p$ prime and $e\ge1$.

**Theorem.** For every $n,r\ge2$,

1. $K_r(n)=H_r(n,1)$ if and only if $n$ is a prime power.
2. If $n$ is not a prime power, then $K_r(n)\ge H_r(n,2)$.
3. The second bound is sharp for every fixed $r$. Equality holds at $n=2p^e$ for every prime $p>2^r$ and every $e\ge1$. These examples exceed any prescribed bound.

For $r=2$ the two thresholds are $n+1$ and $n+2$. For $r=3$ they are $n^2+n+1$ and $n^2+2n+4$. Equality in part 3 is a sufficient condition. The result does not classify all inputs attaining the second threshold.

| $n$ | Type | Lower bound for $K_3$ | Exact $K_3$ | Prime giving the upper bound |
|---:|---|---:|---:|---:|
| 6 | $2\cdot3$ | 52 | 52 | 5 |
| 8 | $2^3$ | 73 | 73 | 2 |
| 15 | $3\cdot5$ | 259 | 279 | 13 |
| 22 | $2\cdot11$ | 532 | 532 | 11 |

At $n=22$ the lower bound is $484+44+4=532$. The exponent of 11 in $22!$ is 2. In $10648!$ it is $968+88+8=1064$. Hence the 533rd copy of $22!$ would require two more factors of 11 than are available. The example $n=15$ shows why the second statement is an inequality.

## 2. A factorial divisibility lemma

For a prime $p$ write $V(x)=v_p(x!)$. We use the following elementary relations.

$$
V(x+y)\ge V(x)+V(y),\qquad V(pq+b)=q+V(q)\quad(0\le b<p).
$$

The first follows from the integrality of a binomial coefficient. In the second, the multiples of $p$ contribute $q$ factors of $p$ initially, followed by the factors of $p$ in $q!$. In particular $V(ax)\ge xV(a)$ for all nonnegative integers $a,x$.

**Scaling lemma.** For $n\ge1$ and $a\ge0$,

$$
V(an)\ge aV(n)+V(a).
$$

If $n$ is not a power of this particular prime $p$, including the zeroth power among the excluded values, the last term can be replaced by $2V(a)$.

**Proof.** Induct on $n$. For $1\le n<p$, use $V(n)=0$ and $V(an)\ge nV(a)$. If $n$ is not a power of $p$, then $n\ge2$ in this case. Otherwise, for $n\ge p$, write $n=pq+b$ with $1\le q<n$ and $0\le b<p$. Then

$$
V(an)\ge V(paq)+V(ab)=aq+V(aq)+V(ab).
$$

The first claim follows by applying induction to $q$ and using $V(n)=q+V(q)$. For the stronger claim, if $b>0$, then $V(ab)\ge V(a)$ supplies the additional term. If $b=0$ and $n$ is not a power of $p$, then neither is $q$. Apply the stronger induction hypothesis to $q$. This proves both claims.

For $n\ge2$, take $c=1$ in all cases or $c=2$ when $n$ is not a prime power. Applying the lemma at every prime gives the mixed divisibility relation

$$
(n!)^a(a!)^c\mid(an)!.
$$

Set $a=n^r$. If $(n!)^{H_r(n,c)}\mid(n^r)!$, the relation gives $(n!)^{n^r+cH_r(n,c)}\mid(n^{r+1})!$. Induction from $H_0=0$ proves both lower bounds.

## 3. Exactness and sharpness

Iterating $V(px)=x+V(x)$ gives $V(ap^e)=aV(p^e)+V(a)$ for $e\ge0$. Let $n=cp^e$ with $c\ge1$, $e\ge1$, and $c^r<p$. For $0\le j\le r$, $V(c^j)=0$, so

$$
V(n^j)=c^jV(p^{ej}).
$$

For $j<r$ this also gives $V(cn^j)=cV(n^j)$. Since $V(n)=cV(p^e)$, we obtain

$$
V(n^{j+1})=n^j V(n)+cV(n^j).
$$

The initial value $V(1)=0$ yields $V(n^r)=H_r(n,c)V(n)$. As $p\le n$, we have $V(n)>0$. Any exponent larger than $H_r(n,c)$ therefore fails at $p$.

Take $c=1$ to prove exactness for prime powers. For $r\ge2$, $H_r(n,2)>H_r(n,1)$, so the converse follows from the second lower bound. Take $c=2$ and $p>2^r$ to prove sharpness. The input $2p^e$ has two distinct prime factors. For fixed $r$, arbitrarily large primes $p$ give arbitrarily large examples even with $e=1$.

## 4. Relation to earlier work

Murthy's [OEIS A096127](https://oeis.org/A096127) concerns the square index. The [registered statement](https://github.com/lefttosolve2/open-math-agents/pull/7729) asks for the implication from maximal exponent $n+1$ to prime-power status. The [merged proof by ecirak42](https://github.com/lefttosolve2/open-math-agents/pull/9260) and [another submission](https://github.com/lefttosolve2/open-math-agents/pull/9438) use digit sums. The [trureturing formalization](https://www.trureturing.org/research/oeis-a096127-factorial-square-divisibility-prime-power/) establishes the biconditional for the square. A [further submission](https://github.com/lefttosolve2/open-math-agents/pull/261928) uses a block partition argument and a binomial gcd.

Here the induction divides the argument by a prime, tracks an arbitrary multiplier $a$, and iterates the resulting inequality. The extension consists of the all-degree thresholds and an explicit family giving equality in the second bound. The comparison is relative to the cited work. No claim of historical priority is made.

## 5. Formalization and reproducibility

The formalization uses `Exact n r h` to mean that for every natural $k$, divisibility holds precisely when $k\le h$. This expresses the maximum without an optimization operator.

| Lean declaration in `A096127` | Mathematical content |
|---|---|
| `geometric_identity` | Identity for the recursively defined sum |
| `scale`, `mixed` | Prime valuations and mixed factorial divisibility |
| `lower` | Lower bound in every degree |
| `tight`, `prime_exact` | Matching valuation and prime-power equality |
| `characterization` | Equivalence for all $n,r\ge2$ |
| `twice_prime_power`, `sharp_beyond` | Explicit sharp family and unboundedness |
| `cubic` | Cubic specialization |

The final declaration `OMA.solution` proves the original square-index target. The local project checker evaluates that target. The direct Lean audit covers the additional declarations. See [source](../proofs/oeis-a096127.lean), [verification record](../evidence/verification.json), and [reproduction instructions](../README.md). The [Python calculations](../examples.py) independently evaluate

$$
K_r(n)=\min_{p\le n,\ p\ \mathrm{prime}}
\left\lfloor\frac{v_p((n^r)!)}{v_p(n!)}\right\rfloor.
$$

They provide finite illustrations of the general proof. OpenAI Codex assisted with the derivation, Lean formalization, computations, and exposition.
