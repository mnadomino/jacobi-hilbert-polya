import Spectral.DiskData

/-! Truncation on the vertical edge for a family varying with the rectangle. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology

/-- On the omitted tails the Gaussian second moment absorbs the factor `R²`. -/
theorem trunc_tail (F : ℝ → ℝ → ℂ) (h : ∀ R : ℝ, Integrable (F R))
    (C b : ℝ) (hC : 0 ≤ C) (hb : 0 < b)
    (bound : ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, ‖F R t‖ ≤ C * Real.exp (-b*t^2) * R^2) :
    Tendsto (fun R : ℝ => (∫ t, F R t) - ∫ t in -R..R, F R t) atTop (𝓝 0) := by
  let tail (R : ℝ) := (Set.Ioc (-R) R)ᶜ.indicator (F R)
  have major : Integrable (fun t : ℝ => C * (t^2 * Real.exp (-b*t^2))) := by
    simpa only [Real.rpow_two] using
      (integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)).const_mul C
  have lim : Tendsto (fun R => ∫ t, tail R t) atTop (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ major ?_
    · exact Eventually.of_forall fun R =>
        (h R).aestronglyMeasurable.indicator measurableSet_Ioc.compl
    · filter_upwards [bound, eventually_ge_atTop (0 : ℝ)] with R hR hpos
      refine ae_of_all _ fun t => ?_
      unfold tail
      by_cases ht : t ∈ Set.Ioc (-R) R
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht), norm_zero]
        positivity
      have hsq : R^2 ≤ t^2 := by
        rw [sq_le_sq, abs_of_nonneg hpos]
        exact le_of_not_gt fun hlt => ht ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
      rw [Set.indicator_of_mem (Set.mem_compl ht), ← mul_assoc, mul_right_comm C (t^2)]
      exact (hR t).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    · refine ae_of_all _ fun t => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |t|] with R ht
      have hin : t ∈ Set.Ioc (-R) R := ⟨(abs_lt.mp ht).1, (abs_lt.mp ht).2.le⟩
      exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hin) (F R)).symm
  rw [integral_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  unfold tail
  rw [integral_indicator measurableSet_Ioc.compl, setIntegral_compl measurableSet_Ioc (h R),
    intervalIntegral.integral_of_le (neg_le_self hR)]

#check trunc_tail
#print axioms trunc_tail
end HilbertPolya.Spectral.PrimeBands
