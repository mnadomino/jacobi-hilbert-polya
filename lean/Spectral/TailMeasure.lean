import Spectral.TruncatedNormal

/-! Measurability for the comparison of the clipped and whole Gaussian sums. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open MeasureTheory

theorem continuous_kernel (q J : ℕ) (T : ℝ) : Continuous (kernel q J T) := by
  unfold kernel
  fun_prop

/-- The totalized series is measurable even off the set of summability. -/
theorem measurable_smooth (q J : ℕ) (T : ℝ) : Measurable (smooth q J T) := by
  unfold smooth
  refine Measurable.tsum (f := fun p u => term q J T u p) fun p => ?_
  by_cases hp : p.Prime
  · simp only [term, hp, ↓reduceIte]
    exact (continuous_const.mul ((continuous_kernel q J T).comp
      (continuous_const.add continuous_id))).measurable
  · simp only [term, hp, ↓reduceIte]
    exact measurable_const

-- Keep hs in the band comparison interface. Measurable.tsum needs no convergence input.
set_option linter.unusedVariables false in
theorem measurable_diff {q J l : ℕ} (hc : CDF q l (law q J l) 1)
    (hs : ∀ u ∈ bandDomain q J l, Summable (term q J (bandTime q J l) u)) :
    AEStronglyMeasurable (fun u => finiteSum q J l (distributed q (law q J) l) u -
      smooth q J (bandTime q J l) u) (volume.restrict (bandDomain q J l)) := by
  have hd : Measurable (distributed q (law q J) l) :=
    hc.mono.measurable.sub (hc.mono.measurable.comp (measurable_id.sub measurable_const))
  have hf : Measurable (finiteSum q J l (distributed q (law q J) l)) := by
    unfold finiteSum
    exact Finset.measurable_fun_sum _ fun p _ =>
      measurable_const.mul (hd.comp (measurable_const.add measurable_id))
  exact (hf.sub (measurable_smooth q J (bandTime q J l))).aestronglyMeasurable

#check measurable_diff
#print axioms continuous_kernel
#print axioms measurable_smooth
#print axioms measurable_diff
end HilbertPolya.Spectral.PrimeBands.Normal
