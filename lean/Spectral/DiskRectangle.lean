import Spectral.GammaLine
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A finite contour bound for the holomorphic remainder after removing poles. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology

/-- Only the portions of the two vertical lines inside the rectangle need to
reflect. With both integrals oriented upwards they have opposite signs. -/
theorem rect_bound_on (F : ℂ → ℂ) (R M : ℝ) (hr : 4 ≤ R)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 2*R → DifferentiableAt ℂ F z)
    (he : ∀ t : ℝ, |t| ≤ R → F (vertical (-1) t) = -F (vertical 2 (-t)))
    (h : ∀ a : ℝ, a ∈ Set.Icc (-1 : ℝ) 2 → ∀ t : ℝ, |t| = R → ‖F (vertical a t)‖ ≤ M) :
    ‖∫ t in -R..R, F (vertical 2 t)‖ ≤ 3*M := by
  have hab : (-1 : ℝ) ≤ 2 := by norm_num
  have hR : 0 ≤ R := by linarith
  have hRR : -R ≤ R := neg_le_self hR
  let H := fun t : ℝ => ∫ a in (-1 : ℝ)..2, F (vertical a t)
  let V := fun a : ℝ => ∫ t in -R..R, F (vertical a t)
  have rect : H (-R) - H R + Complex.I * V 2 - Complex.I * V (-1) = 0 := by
    have eq := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ⟨-1, -R⟩ ⟨2, R⟩ (by
        intro z hz
        have hx : z.re ∈ Set.uIcc (-1 : ℝ) 2 := hz.1
        have hy : z.im ∈ Set.uIcc (-R) R := hz.2
        rw [Set.uIcc_of_le hab] at hx
        rw [Set.uIcc_of_le hRR] at hy
        have hx' : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have hy' : |z.im| ≤ R := abs_le.mpr hy
        exact (hd z (z.norm_le_abs_re_add_abs_im.trans (by linarith))).differentiableWithinAt)
    simpa only [H, V, vertical, mul_comm Complex.I, smul_eq_mul] using eq
  have reflect : V (-1) = -V 2 := by
    calc
      V (-1) = ∫ t in -R..R, -F (vertical 2 (-t)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hRR] at ht
        exact he t (abs_le.mpr ht)
      _ = -V 2 := by
        rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_neg (fun t => F (vertical 2 t)), neg_neg]
  have bound (t : ℝ) (ht : |t| = R) : ‖H t‖ ≤ 3*M := by
    have b : ‖H t‖ ≤ M * |2 - (-1 : ℝ)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro a ha
      rw [Set.uIoc_of_le hab] at ha
      exact h a ⟨ha.1.le, ha.2⟩ t ht
    norm_num at b
    rwa [mul_comm]
  rw [reflect] at rect
  have twice : 2 * (Complex.I * V 2) = H R - H (-R) := by
    linear_combination rect
  have est := norm_sub_le (H R) (H (-R))
  rw [← twice, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat] at est
  change ‖V 2‖ ≤ 3*M
  linarith only [est, bound R (abs_of_nonneg hR), bound (-R) (by rw [abs_neg, abs_of_nonneg hR])]

/-- Bound the right edge by the width times the common horizontal bound. -/
theorem rect_bound (F : ℂ → ℂ) (R M : ℝ) (hr : 4 ≤ R)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 2*R → DifferentiableAt ℂ F z)
    (he : ∀ t : ℝ, F (vertical (-1) t) = -F (vertical 2 (-t)))
    (h : ∀ a : ℝ, a ∈ Set.Icc (-1 : ℝ) 2 → ∀ t : ℝ, |t| = R → ‖F (vertical a t)‖ ≤ M) :
    ‖∫ t in -R..R, F (vertical 2 t)‖ ≤ 3*M :=
  rect_bound_on F R M hr hd (fun t _ => he t) h

#check rect_bound_on
#print axioms rect_bound_on
#check rect_bound
#print axioms rect_bound
end HilbertPolya.Spectral.PrimeBands
