import Spectral.RightLine
import Mathlib.Analysis.Fourier.Inversion

/-! Fourier inversion in the angular frequency of the upward vertical line. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic
open scoped Real FourierTransform

private lemma lineIntegral_rescale (F : ℝ → ℂ) :
    lineIntegral F = ∫ u : ℝ, F (-(2 * π) * u) := by
  rw [lineIntegral, Measure.integral_comp_mul_left, abs_inv, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * π), Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, div_eq_inv_mul]

/-- The forward phase is positive. The change of frequency `t = -2πu`
accounts for both the sign in Mathlib's transform and the line measure. -/
theorem angular_invert (g : ℝ → ℂ) (hg : Continuous g) (hi : Integrable g)
    (hF : Integrable (fun t : ℝ => ∫ x : ℝ, g x * Complex.exp ((t : ℂ) * Complex.I * x)))
    (x : ℝ) :
    lineIntegral (fun t => (∫ y : ℝ, g y * Complex.exp ((t : ℂ) * Complex.I * y)) *
      wave x t) = g x := by
  let F (t : ℝ) := ∫ y : ℝ, g y * Complex.exp ((t : ℂ) * Complex.I * y)
  have hscale : 𝓕 g = fun u : ℝ => F (-(2 * π) * u) := by
    funext u
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold F
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hfi : Integrable (𝓕 g) := by
    rw [hscale]
    exact hF.comp_mul_left' (neg_ne_zero.mpr (by positivity : 2 * π ≠ 0))
  change lineIntegral (fun t => F t * wave x t) = g x
  rw [lineIntegral_rescale, ← hi.fourierInv_fourier_eq hfi (hg.continuousAt (x := x)),
    Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, hscale]
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul, mul_comm, wave]
  congr 2
  push_cast
  ring

#check angular_invert
#print axioms angular_invert
end HilbertPolya.Spectral.PrimeBands
