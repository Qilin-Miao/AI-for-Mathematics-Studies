import Mathlib

/-!
# Sharp stabilization of differences in the reciprocal-sum triangle

Author: Qilin Miao
OpenAI Codex assisted with the derivation, formalization and checks.

Jens Voß posed the diagonal question in OEIS A156869 and A156870.
Franklin T. Adams-Watters observed how removing a one relates adjacent entries.
The diagonal L = 2k is treated in open-math-agents PR 30221 by grp06.
Here we count the omitted layers, prove a sharp growth rule for arbitrary
minimum denominator, and derive the exact transition for every backward gap.
-/

namespace ReciprocalGaps
open Multiset

def mass (s : Multiset ℕ) : ℚ := (s.map (fun d : ℕ => (1 : ℚ) / d)).sum

def family (b L : ℕ) (q : ℚ) : Set (Multiset ℕ) :=
  {s | s.card = L ∧ (∀ d ∈ s, b ≤ d) ∧ mass s = q}

noncomputable def C (b L k : ℕ) := (family b L (k : ℚ)).ncard

theorem mass_cons (d : ℕ) (s : Multiset ℕ) :
    mass (d ::ₘ s) = 1 / (d : ℚ) + mass s := by simp [mass]

theorem mass_bound {b L : ℕ} {q : ℚ} {s : Multiset ℕ}
    (hb : 0 < b) (hs : s ∈ family b L q) : q * b ≤ (L : ℚ) := by
  obtain ⟨hc,hm,rfl⟩ := hs
  have h := Multiset.sum_le_card_nsmul (s.map (fun d : ℕ => (1 : ℚ)/d))
      (1/(b : ℚ)) (by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp hx
    exact one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast hm d hd))
  rw [card_map, hc, nsmul_eq_mul, mul_one_div] at h
  exact (le_div_iff₀ (by exact_mod_cast hb : (0 : ℚ) < b)).mp h

theorem finite_family {b : ℕ} (hb : 0 < b) (L : ℕ) (q : ℚ) :
    (family b L q).Finite := by
  induction L generalizing q with
  | zero =>
    exact (Set.finite_singleton 0).subset fun _ hs => Multiset.card_eq_zero.mp hs.1
  | succ L ih =>
    by_cases hq : 0 < q
    · obtain ⟨N,hN⟩ := exists_nat_gt (((L+1 : ℕ) : ℚ)/q)
      refine (Set.finite_iUnion (fun d : Fin N => (ih (q-1/(d.val : ℚ))).image
        (fun t : Multiset ℕ => d.val ::ₘ t))).subset ?_
      intro s hs
      have hex : ∃ d ∈ s, d < N := by
        by_contra! hn
        have hN' : 0 < N := by
          exact_mod_cast lt_trans (by positivity : (0 : ℚ) < ((L+1 : ℕ) : ℚ)/q) hN
        have h := mass_bound hN' (s := s) (L := L+1) (q := q) ⟨hs.1,hn,hs.2.2⟩
        linarith [(div_lt_iff₀ hq).mp hN]
      obtain ⟨d,hd,hlt⟩ := hex
      obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hd
      refine Set.mem_iUnion.mpr ⟨⟨d,hlt⟩, t, ?_, rfl⟩
      obtain ⟨hc,hm,he⟩ := hs
      rw [card_cons] at hc
      rw [mass_cons] at he
      exact ⟨by omega, fun x hx => hm x (mem_cons_of_mem hx),
        show mass t = q-1/(d : ℚ) by linarith⟩
    · suffices family b (L+1) q = ∅ by rw [this]; exact Set.finite_empty
      apply Set.eq_empty_of_forall_notMem
      intro s hs
      obtain ⟨d,hd⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hs.1]; omega)
      obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hd
      apply hq
      rw [← hs.2.2,mass_cons]
      have hdpos := lt_of_lt_of_le hb (hs.2.1 d (mem_cons_self _ _))
      refine add_pos_of_pos_of_nonneg (by positivity) ?_
      apply Multiset.sum_nonneg
      intro x hx
      obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hx
      positivity

/-- Every admissible integer target is attained, by successive unit-fraction splits. -/
theorem feasible {b k L : ℕ} (hb : 0 < b) (hk : 0 < k) (h : b*k ≤ L) :
    (family b L k).Nonempty := by
  induction L, h using Nat.le_induction with
  | base =>
    refine ⟨replicate (b*k) b, card_replicate _ _, fun d hd => ?_, ?_⟩
    · exact le_of_eq (eq_of_mem_replicate hd).symm
    · simp only [mass, map_replicate, sum_replicate, nsmul_eq_mul, Nat.cast_mul]
      field_simp
  | succ L h ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < s.card by rw [hs.1]; exact lt_of_lt_of_le (Nat.mul_pos hb hk) h)
    have hx' := hs.2.1 x hx
    have hx0 := lt_of_lt_of_le hb hx'
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨hc,hm,he⟩ := hs
    refine ⟨(x+1) ::ₘ (x*(x+1)) ::ₘ t, by simp only [card_cons] at *; omega, ?_, ?_⟩
    · intro d hd
      simp only [mem_cons] at hd
      rcases hd with rfl | rfl | hd
      · omega
      · exact hx'.trans (Nat.le_mul_of_pos_right _ (by omega))
      · exact hm d (mem_cons_of_mem hd)
    · rw [mass_cons] at he
      rw [mass_cons, mass_cons, ← he]
      push_cast
      field_simp
      ring

theorem positive {b k L : ℕ} (hb : 0 < b) (hk : 0 < k) (h : b*k ≤ L) :
    0 < C b L k :=
  (Set.ncard_pos (finite_family hb L k)).mpr (feasible hb hk h)

def pad (b i : ℕ) (s : Multiset ℕ) := replicate i b + s

theorem pad_mem {b : ℕ} (i L k : ℕ) (s : Multiset ℕ) :
    pad b i s ∈ family b (L+i) ((k : ℚ)+i/(b : ℚ)) ↔ s ∈ family b L k := by
  have eq : mass (pad b i s) = i/(b : ℚ) + mass s := by
    simp [mass,pad,nsmul_eq_mul,div_eq_mul_inv]
  unfold family
  simp only [Set.mem_ofPred_eq,eq]
  simp only [pad,card_add,card_replicate,mem_add]
  constructor
  · rintro ⟨hc,hm,he⟩
    exact ⟨by omega, fun x hx => hm x (Or.inr hx), by linarith⟩
  · rintro ⟨hc,hm,he⟩
    refine ⟨by omega, ?_, by linarith⟩
    intro x hx
    rcases hx with hx | hx
    · exact le_of_eq (eq_of_mem_replicate hx).symm
    exact hm x hx

theorem pad_full {b L k : ℕ} (hb : 0 < b) (h : L ≤ (b+1)*k) (i : ℕ) :
    pad b i '' family b L k = family b (L+i) ((k : ℚ)+i/(b : ℚ)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact (pad_mem i L k s).mpr hs
  induction i with
  | zero =>
    intro s hs
    exact ⟨s,by simpa using hs,by simp [pad]⟩
  | succ i ih =>
    intro s hs
    have hmem : b ∈ s := by
      by_contra hn
      have hm : ∀ d ∈ s, b+1 ≤ d := by
        intro d hd
        have := hs.2.1 d hd
        have : d ≠ b := by rintro rfl; contradiction
        omega
      have hle := mass_bound (Nat.succ_pos b) (s := s) (L := L+(i+1))
        (q := (k : ℚ)+((i+1 : ℕ) : ℚ)/b) ⟨hs.1,hm,hs.2.2⟩
      have hbase : (L : ℚ) ≤ (b+1)*(k : ℚ) := by exact_mod_cast h
      push_cast at hle
      have hc : ((i : ℚ)+1)/b * b = (i : ℚ)+1 := div_mul_cancel₀ _ (by positivity)
      have hp : 0 < ((i : ℚ)+1)/b := by positivity
      linarith
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hmem
    obtain ⟨hc,hm,he⟩ := hs
    rw [card_cons] at hc
    rw [mass_cons] at he
    push_cast at he
    rw [add_div] at he
    obtain ⟨u,hu,rfl⟩ := ih (show t ∈ family b (L+i) ((k : ℚ)+i/(b : ℚ)) from
      ⟨by omega, fun d hd => hm d (mem_cons_of_mem hd), by linarith⟩)
    exact ⟨u,hu,by simp [pad,replicate_succ]⟩

theorem step_embedding {b : ℕ} (hb : 0 < b) (L k : ℕ) :
    pad b b '' family b L k ⊆ family b (L+b) ((k+1 : ℕ) : ℚ) := by
  rintro _ ⟨s,hs,rfl⟩
  simpa [div_self (show (b : ℚ) ≠ 0 by positivity)] using (pad_mem b L k s (b := b)).mpr hs

theorem pad_injective (b i : ℕ) : Function.Injective (pad b i) :=
  fun _ _ h => add_left_cancel h

theorem step_mono {b : ℕ} (hb : 0 < b) (L k : ℕ) :
    C b L k ≤ C b (L+b) (k+1) := by
  have h := Set.ncard_le_ncard (step_embedding hb L k) (finite_family hb _ _)
  rwa [Set.ncard_image_of_injective _ (pad_injective _ _)] at h

theorem step_equal {b L k : ℕ} (hb : 0 < b) (h : L ≤ (b+1)*k) :
    C b (L+b) (k+1) = C b L k := by
  have eq := pad_full hb h b
  rw [div_self (by positivity : (b : ℚ) ≠ 0), ← Nat.cast_succ] at eq
  unfold C
  rw [← eq, Set.ncard_image_of_injective _ (pad_injective _ _)]

theorem step_strict {b L k : ℕ} (hb : 0 < b) (h : (b+1)*k < L) :
    C b L k < C b (L+b) (k+1) := by
  obtain ⟨s,hc,hm,he⟩ := feasible (Nat.succ_pos b) (Nat.succ_pos k)
    (show (b+1)*(k+1) ≤ L+b by rw [Nat.mul_succ]; omega)
  have hn : ¬ family b (L+b) ((k+1 : ℕ) : ℚ) ⊆ pad b b '' family b L k := by
    intro hall
    obtain ⟨t,_,rfl⟩ := hall (show s ∈ family b (L+b) ((k+1 : ℕ) : ℚ) from
      ⟨hc,fun d hd => le_trans (by omega : b ≤ b+1) (hm d hd),he⟩)
    have hm' := hm b (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hb.ne',rfl⟩)))
    omega
  have lt := Set.ncard_lt_ncard ⟨step_embedding hb L k,hn⟩ (finite_family hb _ _)
  rwa [Set.ncard_image_of_injective _ (pad_injective _ _)] at lt

/-- The one-step growth threshold, for every positive denominator floor. -/
theorem step_iff {b : ℕ} (hb : 0 < b) (L k : ℕ) :
    C b (L+b) (k+1) = C b L k ↔ L ≤ (b+1)*k := by
  exact ⟨fun he => le_of_not_gt fun h => (step_strict hb h).ne he.symm, step_equal hb⟩

/-- Partition by whether a one occurs. -/
theorem split_one (L k : ℕ) :
    C 1 (L+1) (k+1) = C 1 L k + C 2 (L+1) (k+1) := by
  let A := pad 1 1 '' family 1 L k
  let B := family 2 (L+1) ((k+1 : ℕ) : ℚ)
  have dis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,_,rfl⟩ hs
    have : 2 ≤ 1 := hs.2.1 1 (by simp [pad])
    omega
  have eq : family 1 (L+1) ((k+1 : ℕ) : ℚ) = A ∪ B := by
    apply Set.Subset.antisymm
    · intro s hs
      by_cases h : 1 ∈ s
      · left
        obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem h
        refine ⟨t,(pad_mem 1 L k t (b := 1)).mp ?_,by simp [pad]⟩
        simpa [pad] using hs
      · right
        refine ⟨hs.1, ?_, hs.2.2⟩
        intro d hd
        have := hs.2.1 d hd
        have : d ≠ 1 := by rintro rfl; contradiction
        omega
    · refine Set.union_subset (step_embedding (by decide : 0 < 1) L k) ?_
      exact fun s hs => ⟨hs.1, fun d hd => le_trans (by decide : 1 ≤ 2) (hs.2.1 d hd),hs.2.2⟩
  unfold C
  rw [eq,Set.ncard_union_eq dis ((finite_family (by decide : 0 < 1) L k).image _)
    (finite_family (by decide : 0 < 2) _ _)]
  exact congrArg (· + B.ncard) (Set.ncard_image_of_injective _ (pad_injective 1 1))

noncomputable def layer (n j : ℕ) := C 2 (2*n-j) (n-j)
noncomputable def gap (n r : ℕ) := C 1 (2*n) n - C 1 (2*n-r) (n-r)

/-- A backward difference is the sum of the excluded layers. -/
theorem telescope (n r : ℕ) (h : r ≤ n) :
    C 1 (2*n) n = C 1 (2*n-r) (n-r) + ∑ j ∈ Finset.range r, layer n j := by
  induction r with
  | zero => simp
  | succ r ih =>
    specialize ih (by omega)
    have cut := split_one (2*n-(r+1)) (n-(r+1))
    rw [show 2*n-(r+1)+1 = 2*n-r by omega, show n-(r+1)+1 = n-r by omega] at cut
    rw [ih,cut,Finset.sum_range_succ]
    unfold layer
    omega

theorem gap_sum (n r : ℕ) (h : r ≤ n) :
    gap n r = ∑ j ∈ Finset.range r, layer n j := by
  unfold gap
  rw [telescope n r h]
  omega

theorem layer_positive {n j : ℕ} (h : j < n) : 0 < layer n j :=
  positive (by decide : 0 < 2) (by omega) (by omega)

theorem gap_at_least (n r : ℕ) (h : r ≤ n) : r ≤ gap n r := by
  rw [gap_sum n r h]
  calc
    r = ∑ _j ∈ Finset.range r, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj => layer_positive (lt_of_lt_of_le (Finset.mem_range.mp hj) h)

theorem layer_mono {n j : ℕ} (h : j ≤ n) : layer n j ≤ layer (n+1) j := by
  unfold layer
  rw [show 2*(n+1)-j = 2*n-j+2 by omega, show n+1-j = n-j+1 by omega]
  exact step_mono (by decide) _ _

theorem layer_stable {n j : ℕ} (h : 2*j ≤ n) : layer (n+1) j = layer n j := by
  unfold layer
  rw [show 2*(n+1)-j = 2*n-j+2 by omega, show n+1-j = n-j+1 by omega]
  exact step_equal (by decide) (by omega)

theorem layer_growth {n j : ℕ} (h : j ≤ n) (h' : n < 2*j) :
    layer n j < layer (n+1) j := by
  unfold layer
  rw [show 2*(n+1)-j = 2*n-j+2 by omega, show n+1-j = n-j+1 by omega]
  exact step_strict (by decide) (by omega)

/-- Moving along the triangle adds at least one per layer above floor(n/2). -/
theorem jump_bound (n r : ℕ) (hr : r ≤ n) :
    gap n r + (r - (n/2+1)) ≤ gap (n+1) r := by
  let m := n/2+1
  have count : (∑ j ∈ Finset.range r, if m ≤ j then 1 else 0 : ℕ) = r-m := by
    clear hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ,ih]
      split <;> omega
  rw [gap_sum n r hr, gap_sum (n+1) r (by omega), ← count, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro j hj
  have h : j ≤ n := by have := Finset.mem_range.mp hj; omega
  split
  · exact layer_growth h (by unfold m at *; omega)
  · simpa using layer_mono h

noncomputable def limitGap (r : ℕ) := ∑ j ∈ Finset.range r, C 2 (3*j) j

theorem layer_limit {n j : ℕ} (h : 2*j ≤ n) : layer n j = C 2 (3*j) j := by
  induction n, h using Nat.le_induction with
  | base =>
    unfold layer
    rw [show 2*(2*j)-j = 3*j by omega, show 2*j-j=j by omega]
  | succ n h ih => exact (layer_stable h).trans ih

theorem gap_plateau (n r : ℕ) (hr : r ≤ n) (h : 2*(r-1) ≤ n) :
    gap n r = limitGap r := by
  rw [gap_sum n r hr]
  exact Finset.sum_congr rfl fun j hj => layer_limit (by have := Finset.mem_range.mp hj; omega)

/-- Sharp transition. At every earlier admissible index the count strictly increases. -/
theorem gap_transition (n r : ℕ) (hr : r ≤ n) :
    (gap n r < gap (n+1) r ↔ n < 2*(r-1)) ∧
    (gap (n+1) r = gap n r ↔ 2*(r-1) ≤ n) := by
  by_cases h : 2*(r-1) ≤ n
  · have eq := (gap_plateau (n+1) r (by omega) (by omega)).trans (gap_plateau n r hr h).symm
    omega
  · have := jump_bound n r hr
    omega

theorem gap_iff (n r : ℕ) (hr : r ≤ n) :
    gap n r = limitGap r ↔ 2*(r-1) ≤ n := by
  refine ⟨fun he => ?_, gap_plateau n r hr⟩
  by_contra! h
  have lt := (gap_transition n r hr).1.mpr h
  have mono : MonotoneOn (fun t => gap t r) (Set.Ici r) := by
    intro i hi j hjr hij
    clear hjr
    change r ≤ i at hi
    change gap i r ≤ gap j r
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have := jump_bound j r (by omega)
      omega
  have le : gap (n+1) r ≤ gap (2*(r-1)) r :=
    mono (show r ≤ n+1 by omega) (show r ≤ 2*(r-1) by omega) (by omega)
  rw [gap_plateau _ _ (by omega) le_rfl, ← he] at le
  omega

theorem diagonal (n m : ℕ) : C 1 (2*n+m) (n+m) = C 1 (2*n) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, step_equal (by decide) (by omega), ih]

theorem negative_shift (n r : ℕ) (h : r ≤ n) :
    C 1 (2*n-r) (n-r) + r ≤ C 1 (2*n) n := by
  have hl := gap_at_least n r h
  have ht := telescope n r h
  unfold gap at hl
  omega

/-- Remove a least element from a nonempty multiset of denominators. -/
theorem peel {s : Multiset ℕ} (h : 0 < s.card) :
    ∃ d t, s = d ::ₘ t ∧ ∀ x ∈ t, d ≤ x := by
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp h
  have ne : s.toFinset.Nonempty := ⟨x,by simpa using hx⟩
  obtain ⟨d,hd,least⟩ := Finset.exists_min_image s.toFinset id ne
  obtain ⟨t,eq⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp hd)
  refine ⟨d,t,eq,fun y hy => least y (Multiset.mem_toFinset.mpr ?_)⟩
  rw [eq]
  exact mem_cons_of_mem hy

theorem three_terms : C 2 3 1 = 3 := by
  let S : Finset (Multiset ℕ) := { {2,3,6}, {2,4,4}, {3,3,3} }
  have eq : family 2 3 1 = (S : Set (Multiset ℕ)) := by
    ext s
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hs
      obtain ⟨a,t,rfl,ha⟩ := peel (s := s) (by rw [hs.1]; decide)
      have hc := hs.1
      rw [card_cons] at hc
      obtain ⟨b,u,rfl,hb⟩ := peel (s := t) (by omega)
      rw [card_cons] at hc
      obtain ⟨c,v,rfl,_⟩ := peel (s := u) (by omega)
      rw [card_cons] at hc
      obtain rfl : v = 0 := Multiset.card_eq_zero.mp (by omega)
      have ha2 := hs.2.1 a (mem_cons_self _ _)
      have hab := ha b (mem_cons_self _ _)
      have hbc := hb c (mem_cons_self _ _)
      have ha3 : a ≤ 3 := by
        have h := mass_bound (show 0 < a by omega) (s := a ::ₘ b ::ₘ c ::ₘ 0)
          (q := 1) (L := 3) ⟨hs.1,by simp [hab,hab.trans hbc],hs.2.2⟩
        norm_num at h
        exact_mod_cast h
      have he := hs.2.2
      simp only [mass_cons,show mass 0 = 0 by simp [mass],add_zero] at he
      have hb0 : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
      have hc0 : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
      have hle := one_div_le_one_div_of_le hb0 (show (b : ℚ) ≤ c by exact_mod_cast hbc)
      have bp : 2 < b := by
        by_contra! h
        have : a = 2 := by omega
        have : b = 2 := by omega
        subst a; subst b
        norm_num at he
        linarith [inv_pos.mpr hc0]
      have bound : (b : ℚ) ≤ 4 := by
        have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < (2 : ℚ))
          (show (2 : ℚ) ≤ a by exact_mod_cast ha2)
        have h' : (1 : ℚ)/4 ≤ 1/(b : ℚ) := by linarith
        by_contra! hlt
        exact (not_le_of_gt (one_div_lt_one_div_of_lt (by norm_num : (0 : ℚ) < 4) hlt)) h'
      have hb4 : b ≤ 4 := by exact_mod_cast bound
      have hc' : 0 < c := by omega
      interval_cases a <;> interval_cases b <;> norm_num at he <;>
        field_simp at he <;> norm_cast at he
      all_goals
        first
        | (have : c = 6 := by omega); subst c; decide
        | (have : c = 4 := by omega); subst c; decide
        | (have : c = 3 := by omega); subst c; decide
        | omega
    · rintro (rfl | rfl | rfl) <;> norm_num [family,mass]
  unfold C
  rw [Nat.cast_one,eq,Set.ncard_coe_finset]
  decide

/-- The deficit is exactly four two steps below the diagonal. -/
theorem gap_two (n : ℕ) (h : 2 ≤ n) : gap n 2 = 4 := by
  have z : C 2 0 0 = 1 := by
    have eq : family 2 0 0 = {0} := by
      ext s
      constructor
      · exact fun hs => Multiset.card_eq_zero.mp hs.1
      · rintro (rfl : s = 0)
        simp [family,mass]
    simp [C,eq]
  rw [gap_plateau n 2 h (by omega)]
  norm_num [limitGap,Finset.sum_range_succ,z,three_terms]

end ReciprocalGaps

#print axioms ReciprocalGaps.mass_cons
#print axioms ReciprocalGaps.mass_bound
#print axioms ReciprocalGaps.finite_family
#print axioms ReciprocalGaps.feasible
#print axioms ReciprocalGaps.positive
#print axioms ReciprocalGaps.pad_mem
#print axioms ReciprocalGaps.pad_full
#print axioms ReciprocalGaps.step_embedding
#print axioms ReciprocalGaps.pad_injective
#print axioms ReciprocalGaps.step_mono
#print axioms ReciprocalGaps.step_equal
#print axioms ReciprocalGaps.step_strict
#print axioms ReciprocalGaps.step_iff
#print axioms ReciprocalGaps.split_one
#print axioms ReciprocalGaps.telescope
#print axioms ReciprocalGaps.gap_sum
#print axioms ReciprocalGaps.layer_positive
#print axioms ReciprocalGaps.gap_at_least
#print axioms ReciprocalGaps.layer_mono
#print axioms ReciprocalGaps.layer_stable
#print axioms ReciprocalGaps.layer_growth
#print axioms ReciprocalGaps.jump_bound
#print axioms ReciprocalGaps.layer_limit
#print axioms ReciprocalGaps.gap_plateau
#print axioms ReciprocalGaps.gap_transition
#print axioms ReciprocalGaps.gap_iff
#print axioms ReciprocalGaps.diagonal
#print axioms ReciprocalGaps.negative_shift
#print axioms ReciprocalGaps.peel
#print axioms ReciprocalGaps.three_terms
#print axioms ReciprocalGaps.gap_two
