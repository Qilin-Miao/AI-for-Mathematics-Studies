# Sharp Stabilization of Backward Differences in the Reciprocal-Sum Triangle

**Qilin Miao** · Generalization · Lean 4.33.1 · Version 1.0.0

[Technical note (PDF)](docs/A156870_Technical_Note.pdf) · [Detailed proof](docs/A156870_Technical_Note.md) · [Standalone Lean](proofs/A156870Mathlib.lean) · [Project proof](proofs/oeis-a156870.lean) · [Verification](evidence/verification.json)

## Main result

Write $T(L,k)$ for the number of multisets of $L$ positive denominators with reciprocal sum $k$. Let $C_b(L,k)$ impose the additional restriction that all denominators are at least $b$. For integers $1\le r<n$ define

$$
D_r(n)=T(2n,n)-T(2n-r,n-r).
$$

The difference increases strictly at each $n<2(r-1)$. It attains its eventual value exactly when $n\ge2(r-1)$, and

$$
D_r(n)=\sum_{j=0}^{r-1}C_2(2n-j,n-j),\qquad
P_r=\sum_{j=0}^{r-1}C_2(3j,j).
$$

The first admissible stable index is $\max(r+1,2(r-1))$. For $r=2$ the difference is identically four. For $r=5$ exact enumeration yields 3851, 3869 and 3872 at $n=6,7,8$ respectively. The formula proves that the last value persists once attained.

The result follows from a criterion for arbitrary $b\ge1$. Adding $b$ copies of $b$ induces an injection, and $C_b(L+b,k+1)=C_b(L,k)$ holds exactly when $L\le(b+1)k$.

## Relation to existing work

The diagonal shift question of Jens Voß is recorded in [A156869](https://oeis.org/A156869) and [A156870](https://oeis.org/A156870). The former entry contains the observation of Franklin T. Adams-Watters on removing a one. The [earlier Lean formalization by grp06](https://github.com/lefttosolve2/open-math-agents/pull/30221) proves equality for nonnegative shifts and inequality for admissible negative shifts. The extension counts the loss and determines its exact stabilization threshold. See [scope and sources](docs/Related_Work.md).

## Verification

The [project verdict](evidence/official-verdict.json) is a local check of the exact target `OMA.S_oeis_a156870.main`. The [direct audit](evidence/axiom-audit.txt) covers the 31 mathematical theorems and the project declaration `OMA.solution`. The [independent audit](evidence/mathlib-only-axioms.txt) covers the same 31 theorems with Mathlib alone. Key results include `ReciprocalGaps.step_iff`, `gap_sum`, `jump_bound`, `gap_transition`, `gap_iff` and `gap_two`. Run the two Lean files separately because they define the same namespace and theorems.

### Project reproduction

Use Python 3.10 or later, Git, GNU Bash, GNU timeout, [elan](https://lean-lang.org/install/), a network connection and sufficient disk space for Lean and Mathlib. Linux and macOS are supported by the script. The recorded runs used Linux and prebuilt Mathlib dependencies. On macOS with Homebrew, make GNU Bash and timeout available first.

```bash
brew install bash coreutils
export PATH="$(brew --prefix bash)/bin:$(brew --prefix coreutils)/libexec/gnubin:$PATH"
```

From this directory run the following commands.

```bash
elan toolchain install leanprover/lean4:v4.33.1
python3 verify_lean.py
```

The script retrieves the pinned projects into `.lean-check`, checks source revisions and the statement digest, calls the project checker and audits the declarations. It prints the directory containing the new verification record. Use `--cached` on a subsequent run with the same dependencies. Compare the target, verdict, proof digest and axioms. Run times and transient audit identifiers vary.

### Mathlib-only reproduction

Copy [A156870Mathlib.lean](proofs/A156870Mathlib.lean) to the root of a Lean 4.33.1 project containing Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The formal-conjectures checkout obtained above is such a project. Run the following command there.

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false A156870Mathlib.lean
```

The expected exit code is zero. Only `propext`, `Classical.choice` and `Quot.sound` occur in the audit. A web comment attachment ending in `.lean.txt` contains the project source. For a byte comparison, remove only the final `.txt` suffix.

## Numerical checks

Python uses only the standard library. Run commands from this folder. Enumeration can be expensive at large lengths.

```bash
python3 examples.py
python3 examples.py --case 6 5
python3 examples.py --count 2 3 1
```

The [recorded survey](evidence/examples.json) checks 55 cases of the block criterion, 10 direct gap comparisons and 35 transitions. For an independent comparison download [b156869.txt](https://oeis.org/A156869/b156869.txt) and [b156870.txt](https://oeis.org/A156870/b156870.txt) from OEIS, then run `python3 compare_oeis.py b156869.txt b156870.txt`. The [comparison](evidence/oeis-comparison.json) checks the first six rows of the triangle and the first five diagonal values. Input data files are external. The numerical table illustrates the theorem. The formal proof establishes its universal quantifiers.

Use `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux to check file integrity.

OpenAI Codex assisted with derivation, formalization, verification, enumeration and exposition.
