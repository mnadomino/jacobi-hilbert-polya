import Spectral.BandQueries

/-! Supplement H. Transfer the ordinary prime theta limit to the corrected weights. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Real Filter
open scoped Classical

def thetaLog (u : ℝ) := ∑' p : ℕ, if p.Prime ∧ log p ≤ u then log p else 0

private theorem theta_bounds {δ u : ℝ} (hδ : 0 < δ) (hu : log δ⁻¹ ≤ u) :
    (1 - δ) * (thetaLog u - thetaLog (log δ⁻¹)) ≤
      (∑' p : ℕ, if p.Prime ∧ log p ≤ u then (p : ℝ) * weight p else 0) ∧
    (∑' p : ℕ, if p.Prime ∧ log p ≤ u then (p : ℝ) * weight p else 0) ≤ thetaLog u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp u)
  have finite {v : ℝ} (hv : v ≤ u) (f : ℕ → ℝ) :
      (∑' p : ℕ, if p.Prime ∧ log p ≤ v then f p else 0) =
        ∑ p ∈ Finset.range N, if p.Prime ∧ log p ≤ v then f p else 0 := by
    apply tsum_eq_sum
    intro p hp
    apply ite_eq_right
    rintro ⟨hp', hlog⟩
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
    have hlt := ((log_le_iff_le_exp hpos).mp (hlog.trans hv)).trans_lt hN
    exact hp (Finset.mem_range.mpr (by exact_mod_cast hlt))
  unfold thetaLog
  rw [finite le_rfl (fun p => log p), finite hu (fun p => log p),
    finite le_rfl (fun p => (p : ℝ) * weight p), ← Finset.sum_sub_distrib, Finset.mul_sum]
  have factor (p : ℕ) (hp : p.Prime) :
      (p : ℝ) * weight p = (1 - (p : ℝ)⁻¹) * log p := by
    have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    unfold weight
    field_simp
  constructor
  · apply Finset.sum_le_sum
    intro p _
    by_cases hp : p.Prime ∧ log p ≤ u
    · rw [ite_eq_left hp, ite_eq_left hp]
      by_cases hsmall : log p ≤ log δ⁻¹
      · rw [ite_eq_left ⟨hp.1, hsmall⟩, sub_self, mul_zero]
        exact mul_nonneg (by positivity) (nonnegative_weight hp.1)
      rw [ite_eq_right (fun h => hsmall h.2), sub_zero, factor p hp.1]
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.one_lt.le
      have hinv := inv_le_of_inv_le₀ hδ (le_of_not_ge fun h =>
        hsmall (log_le_log (zero_lt_one.trans_le hp') h))
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hinv _) (log_nonneg hp')
    · rw [ite_eq_right hp, ite_eq_right hp,
        ite_eq_right (fun h => hp ⟨h.1, h.2.trans hu⟩), sub_self, mul_zero]
  · apply Finset.sum_le_sum
    intro p _
    split
    next hp =>
      rw [factor p hp.1]
      exact mul_le_of_le_one_left (log_nonneg (by exact_mod_cast hp.1.one_lt.le))
        (sub_le_self _ (by positivity))
    next => exact le_rfl

theorem corrected_theta (h : Tendsto (fun u => exp (-u) * thetaLog u) atTop (nhds 1)) :
    Tendsto (fun u : ℝ => exp (-u) *
      ∑' p : ℕ, if p.Prime ∧ log p ≤ u then (p : ℝ) * weight p else 0) atTop (nhds 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let δ := (1 - a) / 2
    have hδ : 0 < δ := by unfold δ; linarith
    have lim := (h.sub (tendsto_exp_neg_atTop_nhds_zero.mul_const (thetaLog (log δ⁻¹)))).const_mul
      (1 - δ)
    filter_upwards [lim.eventually (lt_mem_nhds (show a < _ by unfold δ; ring_nf; linarith)),
      eventually_ge_atTop (log δ⁻¹)] with u hu hcut
    rw [← mul_sub, mul_left_comm] at hu
    exact hu.trans_le (mul_le_mul_of_nonneg_left (theta_bounds hδ hcut).1 (exp_pos _).le)
  · intro a ha
    filter_upwards [h.eventually (gt_mem_nhds ha), eventually_ge_atTop (log (1 : ℝ)⁻¹)]
      with u hu hcut
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (theta_bounds zero_lt_one hcut).2
      (exp_pos _).le) hu

#check corrected_theta
#print axioms corrected_theta
end HilbertPolya.Spectral.PrimeBands
