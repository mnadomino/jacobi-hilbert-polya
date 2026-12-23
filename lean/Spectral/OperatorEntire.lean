import Spectral.OperatorGamma

/-! Entire continuation in paper/quotient.tex §2.1. The L² vector K
is integrated with respect to Lebesgue measure throughout. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open Real (exp)
open scoped Topology

namespace HilbertPolya.Spectral.Translation.Theta

private theorem norm_derivative_le {z w : ℂ} (hw : ‖w‖ < ‖z‖ + 1) (x : ℝ) :
    ‖(kernel x : ℂ) * Complex.exp (Complex.I*w*x) * (Complex.I*x)‖ ≤
      exp ((‖z‖+2)*|x|) * kernel x := by
  have he : (Complex.I*w*x).re ≤ (‖z‖+1)*|x| := calc
    _ ≤ ‖Complex.I*w*x‖ := Complex.re_le_norm _
    _ = ‖w‖*|x| := by simp [Real.norm_eq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw.le (abs_nonneg _)
  simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (kernel_pos x), Complex.norm_I, one_mul]
  calc
    _ ≤ kernel x * exp ((‖z‖+1)*|x|) * exp |x| :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (kernel_pos x).le)
        (by linarith [Real.add_one_le_exp |x|]) (abs_nonneg _)
        (mul_nonneg (kernel_pos x).le (Real.exp_pos _).le)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, show (‖z‖+1)*|x|+|x| = (‖z‖+2)*|x| by ring, mul_comm]

/-- The first frequency derivative is absolutely integrable and passes through the integral. -/
theorem integral_K_derivative (z : ℂ) :
    Integrable (fun x : ℝ => K x * Complex.exp (Complex.I*z*x) * (Complex.I*x)) ∧
    HasDerivAt (fun w : ℂ => ∫ x : ℝ, K x * Complex.exp (Complex.I*w*x))
      (∫ x : ℝ, K x * Complex.exp (Complex.I*z*x) * (Complex.I*x)) z := by
  have hs : {w : ℂ | ‖w‖ < ‖z‖+1} ∈ 𝓝 z :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z‖ < ‖z‖+1 by linarith)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : ℝ) => K x * Complex.exp (Complex.I*w*x))
    (F' := fun (w : ℂ) (x : ℝ) => K x * Complex.exp (Complex.I*w*x) * (Complex.I*x))
    hs (Eventually.of_forall fun w => (integrable_K_mul_exp (Complex.I*w)).aestronglyMeasurable)
    (integrable_K_mul_exp (Complex.I*z)) ?_ ?_ (integrable_exp_kernel (‖z‖+2)) ?_
  · exact (integrable_K_mul_exp (Complex.I*z)).aestronglyMeasurable.mul
      (show Continuous (fun x : ℝ => Complex.I*(x : ℂ)) by fun_prop).aestronglyMeasurable
  · filter_upwards [K_volume] with x hx
    intro w hw
    rw [hx]
    exact norm_derivative_le hw x
  · refine ae_of_all _ fun x w _ => ?_
    simpa only [mul_one, mul_assoc] using
      ((((hasDerivAt_id' w).const_mul Complex.I).mul_const (x : ℂ)).cexp).const_mul (K x)

theorem differentiable_integral_K :
    Differentiable ℂ (fun z : ℂ => ∫ x : ℝ, K x * Complex.exp (Complex.I*z*x)) :=
  fun z => (integral_K_derivative z).2.differentiableAt

/-- The positive-sign transform of the quotient generator on the whole complex plane. -/
theorem integral_K_eq_Xi (z : ℂ) :
    (∫ x : ℝ, K x * Complex.exp (Complex.I*z*x)) = Arithmetic.Xi z := by
  have hf : AnalyticOnNhd ℂ (fun w : ℂ => ∫ x : ℝ, K x * Complex.exp (Complex.I*w*x)) univ :=
    fun w _ => differentiable_integral_K.analyticAt w
  have hg : AnalyticOnNhd ℂ Arithmetic.Xi univ := fun w _ => Arithmetic.analyticAt_Xi w
  have h : ∀ᶠ w : ℂ in 𝓝 (-Complex.I), w.im < -1/2 :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (show (-Complex.I).im < -1/2 by norm_num)
  exact congrFun (hf.eq_of_eventuallyEq hg (h.mono fun _ hw => integral_K_eq_Xi_of_im_lt hw)) z

theorem integral_K_eq_Xi_zero : (∫ x : ℝ, K x) = Arithmetic.Xi 0 := by
  simpa using integral_K_eq_Xi 0

/-- The real constant c in the introduction, embedded into ℂ. -/
theorem integral_kernel_eq_Xi_zero : ((∫ x, kernel x : ℝ) : ℂ) = Arithmetic.Xi 0 := by
  rw [← integral_K_eq_Xi_zero, integral_congr_ae K_volume, integral_complex_ofReal]

theorem Xi_zero_re_pos : 0 < (Arithmetic.Xi 0).re := by
  rw [← integral_kernel_eq_Xi_zero, Complex.ofReal_re]
  exact integral_kernel_pos

#check integral_K_derivative
#print axioms integral_K_derivative
#check differentiable_integral_K
#print axioms differentiable_integral_K
#check integral_K_eq_Xi
#print axioms integral_K_eq_Xi
#check integral_K_eq_Xi_zero
#print axioms integral_K_eq_Xi_zero
#check integral_kernel_eq_Xi_zero
#print axioms integral_kernel_eq_Xi_zero
#check Xi_zero_re_pos
#print axioms Xi_zero_re_pos

end HilbertPolya.Spectral.Translation.Theta
