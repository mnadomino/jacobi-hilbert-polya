import Spectral.OperatorStart
import Spectral.OperatorTheta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The even extension of the paired theta series as an actual translation
vector. No identification with a differentiated series or Fourier transform
is used. The representative is also specified for Lebesgue measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open Real (exp)
open scoped ENNReal

namespace HilbertPolya.Spectral.Translation.Theta

private theorem gauss (x : ℝ) : x^2 ≤ exp (2*|x|) := by
  rw [two_mul, Real.exp_add, ← sq, ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) (by linarith [Real.add_one_le_exp |x|]) 2

/-- Absolute exponential moments for every real exponent. -/
theorem integrable_exp_kernel (a : ℝ) :
    Integrable (fun x : ℝ => exp (a*|x|) * kernel x) := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/4)).const_mul
    (128 * exp (a^2))
  refine h.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
  · exact Continuous.mul (by fun_prop) continuous_kernel
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (kernel_pos _))]
  calc
    _ ≤ exp (a*|x|) * (128 * exp (-|x| - exp (2*|x|)/2)) :=
      mul_le_mul_of_nonneg_left (kernel_bound _) (Real.exp_pos _).le
    _ = 128 * exp (a*|x| + (-|x| - exp (2*|x|)/2)) := by rw [Real.exp_add]; ring
    _ ≤ 128 * exp (a^2 + -(1/4) * x^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      nlinarith [gauss x, sq_nonneg (a - |x|/2), sq_abs x, abs_nonneg x]
    _ = _ := by rw [Real.exp_add, mul_assoc]

theorem integrable_kernel : Integrable kernel := by simpa using integrable_exp_kernel 0

theorem integral_kernel_pos : 0 < ∫ x, kernel x :=
  integral_pos_of_integrable_nonneg_nonzero continuous_kernel integrable_kernel
    (fun x => (kernel_pos x).le) (kernel_pos 0).ne'

private theorem density_pos (x : ℝ) : 0 < 2 * Real.cosh (2*x) :=
  mul_pos two_pos (Real.cosh_pos _)

private theorem density_bound (x : ℝ) : 2 * Real.cosh (2*x) ≤ 2 * exp (2*|x|) := by
  rw [Real.cosh_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), two_mul (exp _)]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith [le_abs_self x]))
    (Real.exp_le_exp.mpr (by linarith [neg_le_abs x]))

theorem weighted_bound (x : ℝ) :
    kernel x ^ 2 * (2 * Real.cosh (2*x)) ≤ (128^2 * 2) * exp (-1 * x^2) := by
  calc
    _ ≤ (128 * exp (-|x| - exp (2*|x|)/2))^2 * (2 * exp (2*|x|)) :=
      mul_le_mul (pow_le_pow_left₀ (kernel_pos x).le (kernel_bound x) 2)
        (density_bound x) (density_pos x).le (sq_nonneg _)
    _ = (128^2 * 2) * exp (-exp (2*|x|)) := by
      rw [mul_pow, sq (exp _), mul_mul_mul_comm (128^2), ← Real.exp_add, ← Real.exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [gauss x]))
      (by norm_num)

private theorem weight_meas : Measurable weight := by unfold weight; fun_prop

theorem kernel_memLp : MemLp (fun x => (kernel x : ℂ)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.comp continuous_kernel).aestronglyMeasurable (μ := μ))).mpr
  rw [μ, integrable_withDensity_iff weight_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, weight,
    ENNReal.toReal_ofReal (density_pos _).le]
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (128^2 * 2)).mono'
  · exact ((continuous_kernel.pow 2).mul
      (show Continuous (fun x : ℝ => 2 * Real.cosh (2*x)) by fun_prop)).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (density_pos x).le)]
    exact weighted_bound x

def K : X := kernel_memLp.toLp _

theorem K_ae : K =ᵐ[μ] (fun x => (kernel x : ℂ)) := kernel_memLp.coeFn_toLp

theorem K_volume : K =ᵐ[volume] (fun x => (kernel x : ℂ)) := by
  filter_upwards [(ae_withDensity_iff weight_meas).mp K_ae] with x hx
  exact hx (ENNReal.ofReal_pos.mpr (density_pos x)).ne'

theorem reflect_K : reflect K = K := by
  apply Lp.ext
  refine (reflect_ae K).trans (EventuallyEq.trans ?_ K_ae.symm)
  have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have h := hm.ae_eq_comp K_volume
  filter_upwards [(withDensity_absolutelyContinuous volume weight).ae_le h] with x hx
  exact hx.trans (congrArg Complex.ofReal (kernel_neg x))

theorem K_ne_zero : K ≠ 0 := by
  intro h
  have hz : K =ᵐ[μ] (fun _ => (0 : ℂ)) := h ▸ Lp.coeFn_zero _ _ _
  obtain ⟨x, hx⟩ := (K_volume.symm.trans (show K =ᵐ[volume] (fun _ => (0 : ℂ)) from by
    filter_upwards [(ae_withDensity_iff weight_meas).mp hz] with x hx
    exact hx (ENNReal.ofReal_pos.mpr (density_pos x)).ne')).exists
  exact (kernel_pos x).ne' (Complex.ofReal_eq_zero.mp hx)

#check integrable_exp_kernel
#print axioms integrable_exp_kernel
#check integrable_kernel
#print axioms integrable_kernel
#check integral_kernel_pos
#print axioms integral_kernel_pos
#check weighted_bound
#print axioms weighted_bound
#check kernel_memLp
#print axioms kernel_memLp
#check K
#print axioms K
#check K_ae
#print axioms K_ae
#check K_volume
#print axioms K_volume
#check reflect_K
#print axioms reflect_K
#check K_ne_zero
#print axioms K_ne_zero

end HilbertPolya.Spectral.Translation.Theta
