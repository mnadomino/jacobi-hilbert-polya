import Spectral.OperatorVolume
import Mathlib.Analysis.Complex.Exponential

/-! Dimension-free growth of finite affine determinants. -/
noncomputable section
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.FredholmGrowth

open OperatorApproximation OperatorVolume ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_det_one_add_le (F : H →L[ℂ] H) [FiniteDimensional ℂ H]
    (hF : Summable (singular F)) :
    ‖(1 + F).toLinearMap.det‖ ≤ Real.exp (traceSum F) := by
  rw [determinant_eq _ (rfl : Module.finrank ℂ H = Module.finrank ℂ H)]
  calc
    _ ≤ ∏ i : Fin (Module.finrank ℂ H), (1 + singular F i) := by
      refine Finset.prod_le_prod₀ (fun i _ => singular_nonneg (1 + F) i) fun i _ => ?_
      have h := abs_le.mp (singular_dist_le_norm (1 + F) F i)
      have hnorm : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      rw [add_sub_cancel_right] at h
      linarith only [h.2, hnorm]
    _ ≤ ∏ i : Fin (Module.finrank ℂ H), Real.exp (singular F i) :=
      Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (singular_nonneg F i))
        fun i _ => (add_comm 1 _).le.trans (Real.add_one_le_exp _)
    _ = Real.exp (∑ i : Fin (Module.finrank ℂ H), singular F i) :=
      (Real.exp_sum _ _).symm
    _ ≤ Real.exp (traceSum F) := by
      rw [Fin.sum_univ_eq_sum_range]
      exact Real.exp_le_exp.mpr
        (hF.sum_le_tsum _ fun i _ => singular_nonneg F i)

theorem singular_smul_le (c : ℂ) (F : H →L[ℂ] H) (n : ℕ) :
    singular (c • F) n ≤ ‖c‖ * singular F n := by
  by_cases hc : c = 0
  · simp only [hc, zero_smul, norm_zero, zero_mul]
    exact le_trans (singular_le_norm 0 n) (by simp)
  by_contra! h
  let ε := (singular (c • F) n - ‖c‖ * singular F n) / ‖c‖
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hc'
  obtain ⟨A, hA, ha⟩ := exists_approx F n hε
  have hr : rank (c • A) ≤ (n : Cardinal) := by
    change Module.rank ℂ (LinearMap.range (c • A.toLinearMap)) ≤ (n : Cardinal)
    rw [LinearMap.range_smul _ _ hc]
    exact hA
  have hle := singular_le_error (c • F) (c • A) hr
  rw [← smul_sub, norm_smul] at hle
  have hlt := mul_lt_mul_of_pos_left ha hc'
  change ‖c‖ * ‖F - A‖ < ‖c‖ * (singular F n + ε) at hlt
  have he : ‖c‖ * ε = singular (c • F) n - ‖c‖ * singular F n := by
    rw [mul_comm, show ε = _ / ‖c‖ from rfl, div_mul_cancel₀ _ hc'.ne']
  rw [mul_add, he, add_sub_cancel] at hlt
  exact hlt.not_ge hle

theorem traceSum_smul_le (c : ℂ) (F : H →L[ℂ] H) (hF : Summable (singular F)) :
    Summable (singular (c • F)) ∧ traceSum (c • F) ≤ ‖c‖ * traceSum F := by
  have hs : Summable (fun n => ‖c‖ * singular F n) := hF.mul_left _
  have ht := Summable.of_nonneg_of_le (singular_nonneg (c • F)) (singular_smul_le c F) hs
  refine ⟨ht, ?_⟩
  unfold traceSum
  rw [← tsum_mul_left]
  exact ht.tsum_le_tsum (singular_smul_le c F) hs

theorem traceSum_add_le (F G : H →L[ℂ] H) (hF : Summable (singular F))
    (hG : Summable (singular G)) :
    Summable (singular (F + G)) ∧ traceSum (F + G) ≤ 2 * (traceSum F + traceSum G) := by
  classical
  have hp (n : ℕ) : (∑ i ∈ Finset.range (2 * n), singular (F + G) i) ≤
      2 * (∑ i ∈ Finset.range n, (singular F i + singular G i)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hm := singular_antitone (F + G) (Nat.le_succ (2 * n))
      have hs := singular_add F G n n
      rw [← two_mul] at hs
      linarith only [ih, hm, hs]
  have hbound (n : ℕ) : (∑ i ∈ Finset.range n, singular (F + G) i) ≤
      2 * (traceSum F + traceSum G) := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show n ≤ 2 * n by omega))
      (fun i _ _ => singular_nonneg (F + G) i)).trans
    apply (hp n).trans
    rw [Finset.sum_add_distrib]
    gcongr
    · exact hF.sum_le_tsum _ fun i _ => singular_nonneg F i
    · exact hG.sum_le_tsum _ fun i _ => singular_nonneg G i
  exact ⟨summable_of_sum_range_le (singular_nonneg (F + G)) hbound,
    Real.tsum_le_of_sum_range_le (singular_nonneg (F + G)) hbound⟩

#print axioms norm_det_one_add_le
#print axioms singular_smul_le
#print axioms traceSum_smul_le
#print axioms traceSum_add_le

end HilbertPolya.Spectral.Translation.FredholmGrowth
