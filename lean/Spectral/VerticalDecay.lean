import Spectral.RightLine

/-! Absolute integrability of the Gaussian transform on each horizontal
frequency line and of the unhalved sum on Re w = 2. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic
open scoped Real

private theorem period_bound {P : ℝ} (hP : 0 ≤ P) (a : ℂ) :
    ‖periodMultiplier P a‖ ≤ ∫ x in (0 : ℝ)..P, Real.exp (x * a.re) := by
  rw [periodMultiplier, intervalIntegral.integral_of_le hP, intervalIntegral.integral_of_le hP]
  simpa only [Complex.norm_exp, Complex.re_ofReal_mul] using
    (norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc (0 : ℝ) P))
      (fun x : ℝ => Complex.exp (x * a)))

theorem horizontal_int {q J : ℕ} {T : ℝ} (hq : q.Prime) (hT : 0 < T) (δ b : ℝ) :
    Integrable (fun t : ℝ => transform (test q J T (T+δ)) (t + (b:ℂ)*Complex.I)) := by
  have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  have hv := half_pos (mul_pos (bandVariance_pos J) hT)
  let r := -b - 1/2
  let C := (∫ x in (0 : ℝ)..Real.log q, Real.exp (x*r)) *
    Real.exp ((T+δ)*r + bandVariance J*T/2*r^2)
  refine ((integrable_exp_neg_mul_sq hv).const_mul C).mono' ?_ ?_
  · unfold transform
    apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    have := Normal.continuous_kernel q J T
    unfold Function.uncurry test
    fun_prop
  filter_upwards with t
  have hr : (detectionAlpha (t + (b:ℂ)*Complex.I)).re = r := by
    simp [detectionAlpha_re, r]
  have hi : (detectionAlpha (t + (b:ℂ)*Complex.I)).im = t := by
    simp [detectionAlpha_im]
  rw [transform_test hq hT, norm_gaussianTerm, Nat.cast_one, one_mul]
  refine (mul_le_mul_of_nonneg_right (period_bound hp _) (Real.exp_pos _).le).trans_eq ?_
  rw [gaussianRate, hr, hi, show T * (r + bandVariance J/2 * (r^2 - t^2)) + δ*r =
    ((T+δ)*r + bandVariance J*T/2*r^2) + -(bandVariance J*T/2)*t^2 by ring,
    Real.exp_add, ← mul_assoc]

theorem line_int {q J : ℕ} {T : ℝ} (hq : q.Prime) (hT : 0 < T) (δ : ℝ) :
    Integrable (lineTest (test q J T (T+δ))) := by
  have h₁ := horizontal_int (J := J) hq hT δ (-(3/2))
  have h₂ := (horizontal_int (J := J) hq hT δ (3/2)).comp_neg
  refine (h₁.add h₂).congr ?_
  filter_upwards with t
  simp only [lineTest, Pi.add_apply]
  congr 2 <;> push_cast <;> ring

#check horizontal_int
#check line_int
#print axioms horizontal_int
#print axioms line_int
end HilbertPolya.Spectral.PrimeBands
