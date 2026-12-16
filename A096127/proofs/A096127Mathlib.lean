import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic

/-!
# Factorial divisibility at arbitrary power indices

Author: Qilin Miao
OpenAI Codex assisted with the proof and its formalization.

The square-index question of Murthy is OEIS A096127. The proof in
open-math-agents PR 9260 uses a digit-sum product bound. Here a recursion
on the quotient by p gives a scaling inequality for arbitrary multipliers.
Its iteration yields sharp bounds in every degree.
-/

namespace A096127

/-- The exponent of p in m!. -/
def V (p m : ℕ) := m.factorial.factorization p

/-- H(n,c,r) = n^(r-1) + c n^(r-2) + ... + c^(r-1) for positive r. -/
def H (n c : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => n^r + c * H n c r

theorem geometric_identity (n c r : ℕ) :
    n * H n c r + c^r = n^r + c * H n c r := by
  induction r with
  | zero => simp [H]
  | succ r ih =>
    rw [H, pow_succ, pow_succ]
    nlinarith only [congrArg (fun x => c*x) ih]

theorem superadditive (p a b : ℕ) :
    V p a + V p b ≤ V p (a+b) := by
  have h := (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b))
    (Nat.factorial_ne_zero (a+b))).2 (Nat.factorial_mul_factorial_dvd_factorial_add a b) p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b),
    Finsupp.add_apply] at h
  exact h

theorem copies (p a b : ℕ) : b * V p a ≤ V p (a*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (superadditive p _ _)

theorem multiple {p : ℕ} (hp : p.Prime) (q : ℕ) :
    V p (p*q) = V p q + q := by
  have bridge (m : ℕ) : emultiplicity p m.factorial = (V p m : ℕ) := by
    rw [(Nat.finiteMultiplicity_iff.2 ⟨hp.ne_one, Nat.factorial_pos m⟩).emultiplicity_eq_multiplicity,
      Nat.multiplicity_eq_factorization hp (Nat.factorial_ne_zero m)]
    rfl
  have h := hp.emultiplicity_factorial_mul (n := q)
  rw [bridge, bridge, ← ENat.natCast_add] at h
  exact ENat.natCast_inj.mp h

theorem quotient {p : ℕ} (hp : p.Prime) (q r : ℕ) (hr : r < p) :
    V p (p*q+r) = V p q + q := by
  induction r with
  | zero => exact multiple hp q
  | succ r ih =>
    have h : ¬ p ∣ r+1 := fun hd => (Nat.not_le_of_gt hr) (Nat.le_of_dvd (by omega) hd)
    have hz := Nat.factorization_eq_zero_of_remainder q h
    have prev := ih (by omega)
    unfold V at *
    rw [← Nat.add_assoc, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, Nat.succ_eq_add_one, Nat.add_assoc, hz, zero_add, prev]

theorem small {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : r < p) : V p r = 0 := by
  simpa [V] using quotient hp 0 r hr

/-- The first bound holds for all positive n. A second copy of V(p,a)
is available whenever n is not a nonnegative power of p. -/
theorem scale {p : ℕ} (hp : p.Prime) (a n : ℕ) (hn : 0 < n) :
    a * V p n + V p a ≤ V p (a*n) ∧
    ((∀ e : ℕ, n ≠ p^e) → a * V p n + 2 * V p a ≤ V p (a*n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < p
    · rw [small hp lt, mul_zero, zero_add, zero_add]
      constructor
      · exact le_trans (by simpa using Nat.mul_le_mul_right (V p a) hn) (copies p a n)
      · intro h
        have h1 := h 0
        rw [pow_zero] at h1
        exact le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)) (copies p a n)
    · let q := n / p
      let r := n % p
      have hq : 0 < q := Nat.div_pos (by omega) hp.pos
      have hlt : q < n := Nat.div_lt_self hn hp.one_lt
      have hr : r < p := Nat.mod_lt _ hp.pos
      have he : n = p*q + r := (Nat.div_add_mod n p).symm
      obtain ⟨i1,i2⟩ := ih q hlt hq
      have bound : V p (a*q) + a*q + V p (a*r) ≤ V p (a*n) := by
        conv_rhs => rw [he, mul_add, mul_left_comm a p q]
        rw [← multiple hp]
        exact superadditive p _ _
      have val : V p n = V p q + q := by
        conv_lhs => rw [he]
        exact quotient hp q r hr
      rw [val, mul_add]
      refine ⟨by omega, ?_⟩
      intro h
      by_cases z : r = 0
      · have nq : ∀ e : ℕ, q ≠ p^e := by
          intro e eq
          apply h (e+1)
          rw [he, z, eq, add_zero, pow_succ']
        have := i2 nq
        omega
      · have hcopy : V p a ≤ V p (a*r) := by
          exact le_trans (by simpa using Nat.mul_le_mul_right (V p a) (by omega : 1 ≤ r))
            (copies p a r)
        omega

/-- A single multiplication step for the divisor n!^a * a!^c. -/
theorem mixed {n c : ℕ} (hn : 2 ≤ n)
    (hc : c = 1 ∨ (c = 2 ∧ ¬IsPrimePow n)) (a : ℕ) :
    n.factorial ^ a * a.factorial ^ c ∣ (a*n).factorial := by
  have h₁ := pow_ne_zero a (Nat.factorial_ne_zero n)
  have h₂ := pow_ne_zero c (Nat.factorial_ne_zero a)
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero h₁ h₂) (Nat.factorial_ne_zero _)).1
  intro p
  rw [Nat.factorization_mul h₁ h₂, Finsupp.add_apply]
  by_cases hp : p.Prime
  · simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    obtain ⟨u,v⟩ := scale hp a n (by omega)
    rcases hc with rfl | ⟨rfl, h⟩
    · rw [one_mul]
      exact u
    · apply v
      intro e eq
      cases e with
      | zero => rw [pow_zero] at eq; omega
      | succ e => exact h ((isPrimePow_nat_iff n).2 ⟨p, e+1, hp, by omega, eq.symm⟩)
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, zero_add, le_refl]

theorem lower {n c : ℕ} (hn : 2 ≤ n) (hc : c = 1 ∨ (c = 2 ∧ ¬IsPrimePow n))
    (r : ℕ) : n.factorial ^ H n c r ∣ (n^r).factorial := by
  induction r with
  | zero => simp [H]
  | succ r ih =>
    rw [H, pow_add, mul_comm c, pow_mul, pow_succ n]
    exact dvd_trans (mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd ih c)) (mixed hn hc _)

theorem sharp_scale {p : ℕ} (hp : p.Prime) (e a : ℕ) :
    V p (a*p^e) = a * V p (p^e) + V p a := by
  induction e with
  | zero => simp [V]
  | succ e ih =>
    rw [pow_succ', mul_left_comm a p, multiple hp, multiple hp, ih]
    ring

/-- Equality at a distinguished prime when the leading coefficient raised
to the r-th power is still smaller than the prime. -/
theorem tight {p c : ℕ} (hp : p.Prime) (hc : 0 < c) (e r : ℕ) (hr : c^r < p) :
    V p ((c*p^e)^r) = H (c*p^e) c r * V p (c*p^e) := by
  induction r with
  | zero => simp [H, V]
  | succ r ih =>
    have hr' : c^r < p := lt_of_le_of_lt (Nat.pow_le_pow_right hc (Nat.le_succ _)) hr
    have hc' : c < p := lt_of_le_of_lt
      (by simpa only [pow_one] using Nat.pow_le_pow_right hc (by omega : 1 ≤ r+1)) hr
    have next : V p ((c*p^e)^r*c) = c * V p ((c*p^e)^r) := by
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_succ, sharp_scale hp, sharp_scale hp,
        small hp hr, small hp hr']
      ring
    have base : V p (c*p^e) = c * V p (p^e) := by
      rw [sharp_scale hp, small hp hc', add_zero]
    rw [pow_succ, ← mul_assoc, sharp_scale hp e, next, ih hr', H, base]
    ring

/-- Exact divisibility at all exponents k, expressed without a maximum. -/
def Exact (n r h : ℕ) : Prop :=
  ∀ k : ℕ, n.factorial ^ k ∣ (n^r).factorial ↔ k ≤ h

theorem exact_of_tight {n p r h : ℕ} (hp : p.Prime) (hnp : p ≤ n)
    (hl : n.factorial ^ h ∣ (n^r).factorial)
    (ht : V p (n^r) = h * V p n) : Exact n r h := by
  intro k
  constructor
  · intro hd
    have le := (Nat.factorization_le_iff_dvd (pow_ne_zero k (Nat.factorial_ne_zero n))
      (Nat.factorial_ne_zero _)).2 hd p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at le
    change k * V p n ≤ V p (n^r) at le
    rw [ht] at le
    by_contra! bad
    have pos : 0 < V p n := hp.factorization_pos_of_dvd (Nat.factorial_ne_zero n)
      (Nat.dvd_factorial hp.pos hnp)
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right bad pos)) le
  · intro hk
    exact dvd_trans (pow_dvd_pow _ hk) hl

theorem prime_exact {n : ℕ} (hn : 2 ≤ n) (h : IsPrimePow n) (r : ℕ) :
    Exact n r (H n 1 r) := by
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff n).1 h
  apply exact_of_tight hp _ (lower hn (Or.inl rfl) r)
  · simpa only [one_mul] using tight hp (by decide : 0 < 1) e r (by simpa using hp.one_lt)
  · simpa using Nat.pow_le_pow_right hp.pos he

theorem gap (n r : ℕ) (hr : 2 ≤ r) : H n 1 r < H n 2 r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => simp [H]
  | succ k ih =>
    rw [← Nat.add_assoc, H, H]
    omega

theorem characterization {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    Exact n r (H n 1 r) ↔ IsPrimePow n := by
  refine ⟨fun h => ?_, fun hp => prime_exact hn hp r⟩
  by_contra bad
  have hd := lower hn (Or.inr ⟨rfl, bad⟩) r
  exact (Nat.not_le_of_gt (gap n r hr)) ((h _).1 hd)

theorem twice_prime_power {p e r : ℕ} (hp : p.Prime) (he : 0 < e)
    (hr : 2 ≤ r) (hlt : 2^r < p) :
    ¬ IsPrimePow (2*p^e) ∧ Exact (2*p^e) r (H (2*p^e) 2 r) := by
  have hp2 : 2 < p := lt_of_le_of_lt
    (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r)) hlt
  have hle : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos he
  have hn : 2 ≤ 2*p^e := by omega
  have bad : ¬IsPrimePow (2*p^e) := by
    intro h
    obtain ⟨q,k,hq,_,eq⟩ := (isPrimePow_nat_iff _).1 h
    have htwo : 2 ∣ q^k := eq.symm ▸ (dvd_mul_right 2 (p^e))
    have hpq : p ∣ q^k := by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _
    have h1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 (Nat.prime_two.dvd_of_dvd_pow htwo)
    have h2 := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hpq)
    omega
  exact ⟨bad, exact_of_tight hp (by omega) (lower hn (Or.inr ⟨rfl, bad⟩) r)
    (tight hp (by decide) e r hlt)⟩

theorem sharp_beyond (r B : ℕ) (hr : 2 ≤ r) :
    ∃ n > B, 2 ≤ n ∧ ¬ IsPrimePow n ∧ Exact n r (H n 2 r) := by
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (max B (2^r) + 1)
  have hb : B < p := lt_of_le_of_lt (le_max_left _ _) hl
  have ht : 2^r < p := lt_of_le_of_lt (le_max_right _ _) hl
  have ex := twice_prime_power hp (by decide : 0 < 1) hr ht
  rw [pow_one] at ex
  exact ⟨2*p, by omega, by omega, ex⟩

/-- Cubic specialization. -/
theorem cubic {n : ℕ} (hn : 2 ≤ n) :
    (Exact n 3 (n^2+n+1) ↔ IsPrimePow n) ∧
    (¬IsPrimePow n → n.factorial^(n^2+2*n+4) ∣ (n^3).factorial) := by
  constructor
  · rw [show n^2+n+1 = H n 1 3 by simp [H]; ring]
    exact characterization hn (by decide)
  · intro h
    rw [show n^2+2*n+4 = H n 2 3 by simp [H]; ring]
    exact lower hn (Or.inr ⟨rfl,h⟩) 3

end A096127


#print axioms A096127.geometric_identity
#print axioms A096127.superadditive
#print axioms A096127.copies
#print axioms A096127.multiple
#print axioms A096127.quotient
#print axioms A096127.small
#print axioms A096127.scale
#print axioms A096127.mixed
#print axioms A096127.lower
#print axioms A096127.sharp_scale
#print axioms A096127.tight
#print axioms A096127.exact_of_tight
#print axioms A096127.prime_exact
#print axioms A096127.gap
#print axioms A096127.characterization
#print axioms A096127.twice_prime_power
#print axioms A096127.sharp_beyond
#print axioms A096127.cubic
