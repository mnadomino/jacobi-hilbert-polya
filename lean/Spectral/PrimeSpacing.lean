import Spectral.PrimeBands

/-! Detection §6.1, finite spacing and the squared prime weights. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands

variable {q J l : ℕ}

theorem cellWidth_lt (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l) :
    Real.log q / cellCount q J l < 1 / (bandM q J l)^3 ∧
    1 / (bandM q J l)^3 < 1 / (upper q J l : ℝ) := by
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hq0 : 0 < (q : ℝ) := by linarith
  have hb := one_lt_pow₀ hq1 hl.ne'
  have hm : 0 < bandM q J l := by unfold bandM; positivity
  constructor
  · unfold cellCount
    push_cast
    change Real.log q / ((q : ℝ) * bandM q J l ^ 3) < _
    rw [div_mul_eq_div_div]
    exact div_lt_div_of_pos_right ((div_lt_one hq0).mpr
      (by linarith [Real.log_le_sub_one_of_pos hq0])) (by positivity)
  · unfold upper
    push_cast
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    rw [pow_succ (bandM q J l) 2]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hb (show 102 < J by omega))
      (by positivity : 0 < bandM q J l ^ 2)

theorem log_separation {p r U : ℕ} (hp : 0 < p) (hpr : p < r) (hr : r ≤ U) :
    1 / (U : ℝ) ≤ Real.log r - Real.log p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (hp.trans hpr)
  have hgap : (p : ℝ) + 1 ≤ r := by exact_mod_cast hpr
  have h := Real.log_le_sub_one_of_pos (div_pos hp' hr')
  rw [Real.log_div hp'.ne' hr'.ne'] at h
  have hsum : (p : ℝ) / r + 1 / r ≤ 1 := by
    rw [← add_div, div_le_one hr']
    exact hgap
  exact (one_div_le_one_div_of_le hr' (by exact_mod_cast hr)).trans (by linarith)

/-- The translate and the common shift may be arbitrary. -/
theorem unique_in_interval {p r U : ℕ} {A B t : ℝ}
    (hw : B - A < 1 / (U : ℝ))
    (hp : 0 < p) (hpU : p ≤ U) (hr : 0 < r) (hrU : r ≤ U)
    (hpI : Real.log p + t ∈ Set.Icc A B) (hrI : Real.log r + t ∈ Set.Icc A B) :
    p = r := by
  rcases lt_trichotomy p r with h|h|h
  · linarith only [hw, hpI.1, hrI.2, log_separation hp h hrU]
  · exact h
  · linarith only [hw, hrI.1, hpI.2, log_separation hr h hpU]

theorem translated_cell_unique (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (i : Fin (cellCount q J l)) (j : ℤ) {u : ℝ} {p r : ℕ}
    (hp : 0 < p) (hpU : p ≤ upper q J l) (hr : 0 < r) (hrU : r ≤ upper q J l)
    (hpI : Real.log p - bandTime q J l + u ∈ Set.Icc
      (i.val * (Real.log q / cellCount q J l) + j * Real.log q + (bandM q J l ^ 7)⁻¹)
      (((i.val : ℝ)+1) * (Real.log q / cellCount q J l) + j * Real.log q - (bandM q J l ^ 7)⁻¹))
    (hrI : Real.log r - bandTime q J l + u ∈ Set.Icc
      (i.val * (Real.log q / cellCount q J l) + j * Real.log q + (bandM q J l ^ 7)⁻¹)
      (((i.val : ℝ)+1) * (Real.log q / cellCount q J l) + j * Real.log q - (bandM q J l ^ 7)⁻¹)) : p = r := by
  have shift (x : ℝ) : x - bandTime q J l + u = x + (-bandTime q J l + u) := by ring
  rw [shift] at hpI hrI
  refine unique_in_interval ?_ hp hpU hr hrU hpI hrI
  have hw := cellWidth_lt hq hJ hl
  have hε : 0 ≤ (bandM q J l ^ 7)⁻¹ := by unfold bandM; positivity
  linarith only [hw.1.trans hw.2, hε]

theorem cell_unique (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (s : Selection q J) (i : Fin (cellCount q J l)) {u : ℝ} {p r : ℕ}
    (hp : 0 < p) (hpU : p ≤ upper q J l) (hr : 0 < r) (hrU : r ≤ upper q J l)
    (hpI : Real.log p - bandTime q J l + u ∈ cell s l i)
    (hrI : Real.log r - bandTime q J l + u ∈ cell s l i) : p = r := by
  exact translated_cell_unique hq hJ hl i (s.shift l i) hp hpU hr hrU hpI hrI

/-- Apply to the indicators of one translated cell at fixed u. -/
theorem sum_indicator_sq (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (huniq : ∀ p ∈ s, ∀ r ∈ s, P p → P r → p = r) :
    (∑ p ∈ s, if P p then weight p else 0)^2 =
      ∑ p ∈ s, if P p then weight p ^ 2 else 0 := by
  by_cases h : ∃ p ∈ s, P p
  · obtain ⟨p,hp,hP⟩ := h
    have hoff (r : ℕ) (hr : r ∈ s) (hne : r ≠ p) : ¬ P r :=
      fun hR => hne (huniq r hr p hp hR hP)
    rw [Finset.sum_eq_single_of_mem p hp (fun r hr hne => ite_eq_right (hoff r hr hne)),
      Finset.sum_eq_single_of_mem p hp (fun r hr hne => ite_eq_right (hoff r hr hne)),
      ite_eq_left hP, ite_eq_left hP]
  · have hoff (p : ℕ) (hp : p ∈ s) : ¬ P p := fun hP => h ⟨p,hp,hP⟩
    rw [Finset.sum_eq_zero (fun p hp => ite_eq_right (hoff p hp)),
      Finset.sum_eq_zero (fun p hp => ite_eq_right (hoff p hp))]
    norm_num

private theorem weight_sq_aux {p : ℕ} {L T : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hLp : L ≤ p) (hlog : Real.log p ≤ 2*T) :
    weight p ^ 2 ≤ (2*T / L)^2 := by
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hlog0 := Real.log_nonneg hp1
  have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  apply pow_le_pow_left₀
  · unfold weight
    exact mul_nonneg (sub_nonneg.mpr (by rw [sq]; exact mul_le_of_le_one_right h0 hinv)) hlog0
  · rw [div_eq_inv_mul]
    exact mul_le_mul ((sub_le_self _ (sq_nonneg _)).trans (by
      simpa only [one_div] using one_div_le_one_div_of_le hL hLp))
      hlog hlog0 (by positivity)

private theorem scale_cancel {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (T : ℝ) :
    m^2 * b^102 * (2*T / (m^2 * b^98))^2 = 4*T^2 / (m^2 * b^94) := by
  field_simp
  ring

/-- Any subset of the positive integers in [X/b²,U], including all primes
in that range. The natural-number lower endpoint is m² b^98. -/
theorem sum_weight_sq_le (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 0 < p ∧ ((q ^ l)^J)^2 * (q ^ l)^98 ≤ p ∧ p ≤ upper q J l) :
    ∑ p ∈ s, weight p ^ 2 ≤ 4 * bandTime q J l ^ 2 /
      (bandM q J l ^ 2 * ((q : ℝ)^l)^94) := by
  let b := (q : ℝ)^l
  let m := bandM q J l
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq.pos
  have hb1 : 1 ≤ b := one_le_pow₀ hq1
  have hm1 : 1 ≤ m := one_le_pow₀ hb1
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hm : 0 < m := zero_lt_one.trans_le hm1
  have hU : (upper q J l : ℝ) = m^2 * b^102 := by
    unfold upper
    push_cast
    rfl
  have hT : Real.log (upper q J l) ≤ 2 * bandTime q J l := by
    rw [hU]
    change Real.log (m^2 * b^102) ≤ 2 * Real.log (m^2 * b^100)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    linarith [Real.log_nonneg hb1, Real.log_nonneg hm1]
  have hcard : s.card ≤ upper q J l := by
    have sub : s ⊆ Finset.Icc 1 (upper q J l) :=
      fun p hp => Finset.mem_Icc.mpr ⟨(hs p hp).1, (hs p hp).2.2⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card sub
  let C := (2 * bandTime q J l / (m^2 * b^98))^2
  calc
    _ ≤ s.card • C := by
      apply Finset.sum_le_card_nsmul
      intro p hp
      obtain ⟨hp0, hlow, hhigh⟩ := hs p hp
      have hlow' : m^2 * b^98 ≤ (p : ℝ) := by
        unfold m b bandM
        exact_mod_cast hlow
      exact weight_sq_aux hp0 (by positivity) hlow'
        ((Real.log_le_log (by positivity) (by exact_mod_cast hhigh)).trans hT)
    _ ≤ (upper q J l : ℝ) * C := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = _ := by rw [hU]; exact scale_cancel hm hb _

/-- At a fixed shift, each cell contains at most one contributing integer.
The total coefficient on a given integer is an explicit separate hypothesis.
The finite index set may consist of pairs (i,j). -/
theorem sum_weighted_indicator_sq_le {ι : Type*} (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 0 < p ∧ ((q ^ l)^J)^2 * (q ^ l)^98 ≤ p ∧ p ≤ upper q J l)
    (I : Finset ι) (w : ι → ℝ) (P : ι → ℕ → Prop) [∀ i, DecidablePred (P i)]
    (huniq : ∀ i ∈ I, ∀ p ∈ s, ∀ r ∈ s, P i p → P i r → p = r)
    (hmass : ∀ p ∈ s, (∑ i ∈ I, if P i p then w i else 0) ≤ 1) :
    ∑ i ∈ I, w i * (∑ p ∈ s, if P i p then weight p else 0)^2 ≤
      4 * bandTime q J l ^ 2 / (bandM q J l ^ 2 * ((q : ℝ)^l)^94) := by
  refine le_trans ?_ (sum_weight_sq_le hq s hs)
  calc
    _ = ∑ i ∈ I, ∑ p ∈ s, (if P i p then w i else 0) * weight p ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [sum_indicator_sq s (P i) (huniq i hi), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : P i p <;> simp [h]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (hmass p hp)

#check cellWidth_lt
#print axioms cellWidth_lt
#check log_separation
#print axioms log_separation
#check unique_in_interval
#print axioms unique_in_interval
#check translated_cell_unique
#print axioms translated_cell_unique
#check cell_unique
#print axioms cell_unique
#check sum_indicator_sq
#print axioms sum_indicator_sq
#check sum_weight_sq_le
#print axioms sum_weight_sq_le
#check sum_weighted_indicator_sq_le
#print axioms sum_weighted_indicator_sq_le
end HilbertPolya.Spectral.PrimeBands
