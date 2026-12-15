import OMAStatements.S_oeis_a002742

/-!
# Congruences for the logarithmic numbers via consecutive-product blocks

Proof development and formalization for the AI for Math collection.
Credit: @Miao-Leon-QX (Qixin Miao, ORCID 0009-0003-8664-632X), with Codex assistance.
-/

namespace A002742Blocks

open Finset PowerSeries
open OMA.S_oeis_a002742 (a egf G)

/-- The product of `r` consecutive integers ending at `x` (the empty product is 1). -/
def falling (x : ℤ) (r : ℕ) : ℤ := ∏ i ∈ range r, (x - (i : ℤ))

private theorem falling_succ (x : ℤ) (r : ℕ) :
    falling x (r + 1) = falling x r * (x - (r : ℤ)) := by
  simp only [falling, prod_range_succ]

private theorem falling_append (x : ℤ) (r s : ℕ) :
    falling x (r + s) = falling x r * falling (x - (r : ℤ)) s := by
  simp only [falling, prod_range_add, Nat.cast_add, sub_add_eq_sub_sub]

/-- Among `r` consecutive integers one is divisible by `r`. -/
theorem length_dvd_falling (x : ℤ) {r : ℕ} (hr : 0 < r) :
    (r : ℤ) ∣ falling x r := by
  have hrz : 0 < (r : ℤ) := by exact_mod_cast hr
  let i := (x % (r : ℤ)).toNat
  have hi : (i : ℤ) = x % (r : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x hrz.ne')
  have hiLt : (i : ℤ) < r := hi ▸ Int.emod_lt_of_pos x hrz
  have hiMem : i ∈ range r := mem_range.mpr (by exact_mod_cast hiLt)
  have hd : (r : ℤ) ∣ x - (i : ℤ) := by
    refine ⟨x / (r : ℤ), ?_⟩
    rw [hi, Int.emod_def]
    ring
  exact hd.trans (dvd_prod_of_mem _ hiMem)

/-- Shifting by `d` changes a falling product by a multiple of `d`. -/
theorem falling_shift (x d : ℤ) (r : ℕ) :
    d ∣ falling (x + d) r - falling x r := by
  induction r with
  | zero => simp [falling]
  | succ r ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u * (x + d - (r : ℤ)) + falling x r, ?_⟩
    rw [falling_succ, falling_succ]
    calc
      _ = (falling (x + d) r - falling x r) * (x + d - (r : ℤ)) +
          d * falling x r := by ring
      _ = _ := by rw [hu]; ring

/-- The even-index contribution with index `2*k`. -/
def evenTerm (x : ℤ) (k : ℕ) : ℤ := falling x (k + k) / (k : ℤ)

private theorem evenTerm_mul (x : ℤ) {k : ℕ} (hk : 0 < k) :
    (k : ℤ) * evenTerm x k = falling x (k + k) := by
  rw [evenTerm, falling_append]
  exact Int.mul_ediv_cancel_of_dvd (dvd_mul_of_dvd_left (length_dvd_falling x hk) _)

/-- Divide one block in each term of the product difference, retaining the shift factor. -/
theorem evenTerm_shift (x d : ℤ) {k : ℕ} (hk : 0 < k) :
    d ∣ evenTerm (x + d) k - evenTerm x k := by
  obtain ⟨u, hu⟩ := falling_shift x d k
  obtain ⟨v, hv⟩ := falling_shift (x - (k : ℤ)) d k
  rw [show x - (k : ℤ) + d = x + d - (k : ℤ) by ring] at hv
  obtain ⟨b, hb⟩ := length_dvd_falling (x + d - (k : ℤ)) hk
  obtain ⟨c, hc⟩ := length_dvd_falling x hk
  refine ⟨u * b + c * v, ?_⟩
  have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  apply mul_left_cancel₀ hkz
  rw [mul_sub, evenTerm_mul (x + d) hk, evenTerm_mul x hk]
  calc
    _ = (falling (x + d) k - falling x k) * falling (x + d - (k : ℤ)) k +
        falling x k * (falling (x + d - (k : ℤ)) k - falling (x - (k : ℤ)) k) := by
      rw [falling_append, falling_append]
      ring
    _ = _ := by rw [hu, hv, hb, hc]; ring

/-- The summand of the sign-normalized sequence at index `j`. -/
def term (x : ℤ) (j : ℕ) : ℤ :=
  if j = 0 then 0 else if j % 2 = 1 then 2 * falling x j else evenTerm x (j / 2)

private theorem term_shift (x d : ℤ) (j : ℕ) : d ∣ term (x + d) j - term x j := by
  unfold term
  split_ifs with hj ho
  · simp
  · obtain ⟨u, hu⟩ := falling_shift x d j
    refine ⟨2 * u, ?_⟩
    linear_combination 2 * hu
  · exact evenTerm_shift x d (by omega)

private theorem falling_nat (n j : ℕ) : falling (n : ℤ) j = (n.descFactorial j : ℤ) := by
  by_cases hj : j ≤ n
  · rw [falling, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := mem_range.mp hi; omega : i ≤ n)]
  · have h : n < j := by omega
    rw [falling, prod_eq_zero (mem_range.mpr h) (sub_self (n : ℤ)),
      Nat.descFactorial_of_lt h, Nat.cast_zero]

private theorem term_of_lt {n j : ℕ} (h : n < j) : term (n : ℤ) j = 0 := by
  have hj : j ≠ 0 := by omega
  by_cases ho : j % 2 = 1
  · simp [term, hj, ho, falling_nat, Nat.descFactorial_of_lt h]
  · rw [term, if_neg hj, if_neg ho, evenTerm, show j / 2 + j / 2 = j by omega,
      falling_nat, Nat.descFactorial_of_lt h, Nat.cast_zero, Int.zero_ediv]

/-- The finite sum of integer contributions after removing the alternating sign. -/
def normalized (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), term (n : ℤ) j

private theorem normalized_shift (n m : ℕ) :
    (m : ℤ) ∣ normalized (n + m) - normalized n := by
  have hpad : normalized n = ∑ j ∈ range (n + m + 1), term (n : ℤ) j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    exact term_of_lt (by simp only [mem_range] at hj; omega)
  rw [hpad, normalized, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  simpa only [Nat.cast_add] using term_shift (n : ℤ) (m : ℤ) j

private theorem term_coeff (n j : ℕ) :
    (term (n : ℤ) j : ℚ) = -(-1 : ℚ)^j * ((n.descFactorial j : ℚ) * coeff j G) := by
  by_cases hj : j = 0
  · subst j
    simp [term, G]
  · by_cases ho : j % 2 = 1
    · have hodd : Odd j := Nat.odd_iff.mpr ho
      simp [term, hj, ho, G, hodd.neg_one_pow, falling_nat, mul_comm]
    · have heven : Even j := Nat.even_iff.mpr (by omega)
      have hk : 0 < j / 2 := by omega
      have hkq : (↑(j / 2) : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      have heq := evenTerm_mul (n : ℤ) hk
      rw [show j / 2 + j / 2 = j by omega, falling_nat] at heq
      have heqQ : (↑(j / 2) : ℚ) * (evenTerm (n : ℤ) (j / 2) : ℚ) =
          (n.descFactorial j : ℚ) := by
        simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) heq
      have hjQ : (j : ℚ) = 2 * (↑(j / 2) : ℚ) := by
        exact_mod_cast (show j = 2 * (j / 2) by omega)
      simp only [term, if_neg hj, if_neg ho, G, coeff_mk, heven.neg_one_pow]
      rw [hjQ]
      field_simp
      linear_combination heqQ

private theorem series_formula (n : ℕ) : a n = -(-1 : ℚ)^n * (normalized n : ℚ) := by
  rw [a, egf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, normalized]
  simp only [mul_sum, Int.cast_sum, coeff_mk]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := by have := mem_range.mp hj; omega
  have hf : (n.factorial : ℚ) = (n.descFactorial j : ℚ) * ((n - j).factorial : ℚ) := by
    have hNat : n.factorial = n.descFactorial j * (n - j).factorial := by
      rw [Nat.mul_comm, Nat.factorial_mul_descFactorial h]
    exact_mod_cast hNat
  have hfac : ((n - j).factorial : ℚ) ≠ 0 := by positivity
  have hs : (-1 : ℚ)^n = (-1 : ℚ)^(n - j) * (-1 : ℚ)^j := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hsq : (-1 : ℚ)^j * (-1 : ℚ)^j = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((n.descFactorial j : ℚ) * coeff j G) * (-1 : ℚ)^(n - j) := by
      rw [hf]
      field_simp
    _ = _ := by rw [term_coeff, hs]; linear_combination -((n.descFactorial j : ℚ) * coeff j G *
          (-1 : ℚ)^(n - j)) * hsq

/-- The two congruences follow from this single relation for every shift. -/
theorem shift (n m : ℕ) :
    ∃ c : ℤ, a (n + m) - (-1 : ℚ)^m * a n = (m : ℚ) * c := by
  obtain ⟨u, hu⟩ := normalized_shift n m
  have huQ : (normalized (n + m) : ℚ) - (normalized n : ℚ) = (m : ℚ) * (u : ℚ) := by
    exact_mod_cast hu
  have hs : (-1 : ℚ)^m * -(-1 : ℚ)^n = -(-1 : ℚ)^(n + m) := by rw [pow_add]; ring
  refine ⟨-(-1 : ℤ)^(n + m) * u, ?_⟩
  rw [series_formula (n + m), series_formula n, ← mul_assoc, hs, ← mul_sub, huQ]
  push_cast
  ring

end A002742Blocks

theorem OMA.solution : type_of% @OMA.S_oeis_a002742.main := by
  constructor
  · intro k n _ _
    simpa [pow_mul] using A002742Blocks.shift n (2 * k)
  · intro k n _ _
    simpa [pow_add, pow_mul, Nat.add_assoc] using A002742Blocks.shift n (2 * k + 1)
