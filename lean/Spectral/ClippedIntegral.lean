import Spectral.TruncatedNormal

/-! Integrating the normalized clipped density over a translated window. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open MeasureTheory Set

theorem window_int (v R x P : ℝ) :
    IntervalIntegrable (fun y => (Icc (-R) R).indicator (shape v) (x-y) / mass v R)
      volume 0 P := by
  have hi : IntervalIntegrable ((Icc (-R) R).indicator (shape v)) volume x (x-P) :=
    intervalIntegrable_iff.mpr
      (((continuous v).intervalIntegrable x (x-P) (μ := volume)).def'.indicator measurableSet_Icc)
  simpa only [sub_self, sub_sub_cancel] using (hi.comp_sub_left x).div_const (mass v R)

theorem window {v R x P : ℝ} (hr : 1 ≤ R) (hP : 0 ≤ P) :
    primitive v R x - primitive v R (x-P) =
      ∫ y in (0:ℝ)..P, (Icc (-R) R).indicator (shape v) (x-y) / mass v R := by
  have hx : x-P ≤ x := sub_le_self x hP
  have hc : clip R (x-P) ≤ clip R x := max_le_max le_rfl (min_le_min hx le_rfl)
  have hs : Ioc (clip R (x-P)) (clip R x) = Ioc (x-P) x ∩ Ioc (-R) R := by
    unfold clip
    rw [max_min_distrib_left (-R) x R, max_eq_right (show -R ≤ R by linarith)]
    ext t
    simp only [mem_Ioc, mem_inter_iff, max_lt_iff, min_lt_iff, le_min_iff, le_max_iff]
    grind
  rw [diff, intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left,
    sub_zero, intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le hx,
    setIntegral_indicator measurableSet_Icc, hs]
  exact congrArg (· / mass v R) (setIntegral_congr_set (ae_eq_set_inter .rfl Ioc_ae_eq_Icc))

#check window
#check window_int
#print axioms window
#print axioms window_int
end HilbertPolya.Spectral.PrimeBands.Normal
