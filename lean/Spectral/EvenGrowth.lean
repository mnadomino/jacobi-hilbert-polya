import Spectral.GammaLine
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The unhalved even transform of the Gaussian window in the gamma contour shift. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic
open scoped Real

/- At the removable singularity the interval integral gives exactly the derivative. -/
private theorem period_diff (P : ℝ) : Differentiable ℂ (periodMultiplier P) := by
  have e : periodMultiplier P = dslope (fun z : ℂ => Complex.exp (P * z)) 0 := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · have h : HasDerivAt (fun z : ℂ => Complex.exp (P * z)) (P : ℂ) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (P : ℂ)).cexp
      rw [dslope_same, h.deriv, periodMultiplier_zero]
    · rw [periodMultiplier_eq hz, dslope_of_ne _ hz, slope_def_field]
      simp
  rw [e, ← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
  fun_prop

theorem even_diff {q J : ℕ} {T : ℝ} (hq : q.Prime) (hT : 0 < T) (δ : ℝ) :
    Differentiable ℂ (evenTest (test q J T (T+δ))) := by
  have ht : Differentiable ℂ (transform (test q J T (T+δ))) := by
    rw [funext (transform_test hq hT J δ)]
    have hp := period_diff (Real.log q)
    unfold gaussianTerm detectionAlpha
    simp only [Nat.cast_one, one_mul]
    fun_prop
  unfold evenTest
  fun_prop

private theorem strip_period {P : ℝ} {z : ℂ} (hP : 0 ≤ P) (hz : z.re ≤ 2) :
    ‖periodMultiplier P z‖ ≤ Real.exp (P*2) * P := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := P) (C := Real.exp (P*2)) (f := fun x : ℝ => Complex.exp (x*z)) (by
      intro x hx
      rw [Set.uIoc_of_le hP] at hx
      rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_left hz hx.1.le).trans
        (mul_le_mul_of_nonneg_right hx.2 (by norm_num)))
  simpa [periodMultiplier, abs_of_nonneg hP, mul_comm] using h

private theorem strip_rate {v T : ℝ} (hv : 0 < v) (hT : 0 < T) (δ : ℝ)
    {z : ℂ} (hz : |z.re| ≤ 2) :
    T * gaussianRate v z + δ*z.re ≤
      (|T+δ| * 2 + v*T/2*4) + -(v*T/2)*z.im^2 := by
  have h₁ : (T+δ)*z.re ≤ |T+δ| * 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have h₂ : z.re^2 ≤ 4 := by
    nlinarith [(abs_le.mp hz).1, (abs_le.mp hz).2]
  unfold gaussianRate
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ v*T/2 by positivity)]

/- The two shifted arguments have real parts a−1 and −a and imaginary parts ±t. -/
theorem even_strip {q J : ℕ} {T : ℝ} (hq : q.Prime) (hT : 0 < T) (δ : ℝ) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ a : ℝ, a ∈ Set.Icc (1/2 : ℝ) 2 → ∀ t : ℝ,
      ‖evenTest (test q J T (T+δ)) (vertical a t)‖ ≤ C * Real.exp (-b*t^2) := by
  have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  have hv := bandVariance_pos J
  let b := bandVariance J*T/2
  let K := Real.exp (Real.log q*2) * Real.log q * Real.exp (|T+δ| * 2 + b*4)
  refine ⟨K+K, b, by unfold K; positivity, half_pos (mul_pos hv hT), ?_⟩
  intro a ha t
  have single (s : ℂ) (hr : |(detectionAlpha s).re| ≤ 2)
      (hi : (detectionAlpha s).im^2 = t^2) :
      ‖transform (test q J T (T+δ)) s‖ ≤ K * Real.exp (-b*t^2) := by
    rw [transform_test hq hT, norm_gaussianTerm, Nat.cast_one, one_mul]
    refine (mul_le_mul (strip_period hp (abs_le.mp hr).2)
      (Real.exp_le_exp.mpr (strip_rate hv hT δ hr)) (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le hp)).trans_eq ?_
    rw [hi, Real.exp_add, ← mul_assoc]
  rw [evenTest, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (single _ ?_ ?_) (single _ ?_ ?_))
  all_goals simp [detectionAlpha_re, detectionAlpha_im, vertical]
  all_goals apply abs_le.mpr; constructor <;> linarith [ha.1, ha.2]

#check even_diff
#check even_strip
#print axioms even_diff
#print axioms even_strip
end HilbertPolya.Spectral.PrimeBands
