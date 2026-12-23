import Spectral.OperatorKernel

/-! The paired series in the translation quotient, integrated on the positive
half-line with exponent s = w - 1/2 (or s = I*z for the Fourier convention).
All transform integrals use Lebesgue measure, including those of the L² vector. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace HilbertPolya.Spectral.Translation.Theta

def mellinPair (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (pair n x : ℂ) * Complex.exp (s * x)

private theorem continuous_mellinPair (s : ℂ) (n : ℕ) : Continuous (mellinPair s n) := by
  unfold mellinPair pair v
  fun_prop

theorem integrable_kernel_mul_exp (s : ℂ) :
    Integrable (fun x : ℝ => (kernel x : ℂ) * Complex.exp (s * x)) := by
  refine (integrable_exp_kernel |s.re|).mono' (Continuous.aestronglyMeasurable ?_)
    (ae_of_all _ fun x => ?_)
  · exact Continuous.mul (Complex.continuous_ofReal.comp continuous_kernel) (by fun_prop)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kernel_pos x),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, mul_comm (kernel x)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by rw [← abs_mul]; exact le_abs_self _)) (kernel_pos x).le

private theorem norm_series (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => ‖mellinPair s n x‖) ‖(kernel x : ℂ) * Complex.exp (s * x)‖ := by
  simp only [mellinPair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pair_pos _ hx), abs_of_pos (kernel_pos x)]
  exact (hasSum_kernel hx).mul_right _

theorem integrableOn_mellinPair (s : ℂ) (n : ℕ) :
    IntegrableOn (mellinPair s n) (Ioi 0) := by
  refine Integrable.mono (integrable_kernel_mul_exp s).integrableOn
    (continuous_mellinPair s n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  have h := norm_series s (le_of_lt hx)
  rw [← h.tsum_eq]
  exact h.summable.le_tsum n (fun _ _ => norm_nonneg _)

/-- Equality of the integrated absolute sum with the weighted kernel norm. -/
theorem hasSum_integral_norm_mellinPair (s : ℂ) :
    HasSum (fun n => ∫ x in Ioi (0 : ℝ), ‖mellinPair s n x‖)
      (∫ x in Ioi (0 : ℝ), ‖(kernel x : ℂ) * Complex.exp (s * x)‖) := by
  have h : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      HasSum (fun n => ‖mellinPair s n x‖) ‖(kernel x : ℂ) * Complex.exp (s * x)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_series s (le_of_lt hx)
  refine hasSum_integral_of_dominated_convergence (fun n x => ‖mellinPair s n x‖)
    (fun n => (continuous_mellinPair s n).norm.aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => by simp) (h.mono fun _ hx => hx.summable) ?_ h
  exact (integrable_kernel_mul_exp s).norm.integrableOn.congr
    (h.mono fun _ hx => hx.tsum_eq.symm)

theorem hasSum_integral_mellinPair (s : ℂ) :
    HasSum (fun n => ∫ x in Ioi (0 : ℝ), mellinPair s n x)
      (∫ x in Ioi (0 : ℝ), (kernel x : ℂ) * Complex.exp (s * x)) := by
  have h := hasSum_integral_of_summable_integral_norm
    (fun n => integrableOn_mellinPair s n) (hasSum_integral_norm_mellinPair s).summable
  have he : (∫ x in Ioi (0 : ℝ), ∑' n, mellinPair s n x) =
      (∫ x in Ioi (0 : ℝ), (kernel x : ℂ) * Complex.exp (s * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    exact ((Complex.hasSum_ofReal.mpr (hasSum_kernel (le_of_lt hx))).mul_right _).tsum_eq
  rw [← he]
  exact h

theorem integrable_K_mul_exp (s : ℂ) :
    Integrable (fun x : ℝ => K x * Complex.exp (s * x)) := by
  apply (integrable_kernel_mul_exp s).congr
  filter_upwards [K_volume] with x hx
  rw [hx]

/-- Reflect only the kernel. The exponent changes sign on the second half. -/
theorem hasSum_mellin_K (s : ℂ) :
    HasSum (fun n => (∫ x in Ioi (0 : ℝ), mellinPair s n x) +
      ∫ x in Ioi (0 : ℝ), mellinPair (-s) n x)
      (∫ x : ℝ, K x * Complex.exp (s * x)) := by
  let f := fun x : ℝ => (kernel x : ℂ) * Complex.exp (s * x)
  have hv : (∫ x : ℝ, K x * Complex.exp (s * x)) = ∫ x, f x := by
    apply integral_congr_ae
    filter_upwards [K_volume] with x hx
    simp only [hx, f]
  have hr := integral_comp_neg_Ioi 0 f
  rw [neg_zero] at hr
  have hs : (∫ x in Ioi 0, f x) + (∫ x in Iic 0, f x) = ∫ x, f x := by
    simpa only [compl_Ioi] using integral_add_compl (measurableSet_Ioi (a := (0 : ℝ)))
      (show Integrable f volume from integrable_kernel_mul_exp s)
  rw [hv, ← hs, ← hr]
  simp only [f, kernel_neg, Complex.ofReal_neg, mul_neg]
  simpa only [neg_mul] using
    (hasSum_integral_mellinPair s).add (hasSum_integral_mellinPair (-s))

#check integrable_kernel_mul_exp
#print axioms integrable_kernel_mul_exp
#check integrableOn_mellinPair
#print axioms integrableOn_mellinPair
#check hasSum_integral_norm_mellinPair
#print axioms hasSum_integral_norm_mellinPair
#check hasSum_integral_mellinPair
#print axioms hasSum_integral_mellinPair
#check integrable_K_mul_exp
#print axioms integrable_K_mul_exp
#check hasSum_mellin_K
#print axioms hasSum_mellin_K

end HilbertPolya.Spectral.Translation.Theta
