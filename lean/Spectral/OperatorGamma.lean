import Spectral.OperatorParts
import Spectral.XiFunction

/-! Evaluation in the half-plane of absolute convergence. The mode calculation
uses only the Gamma integral. The zeta input is the shifted Dirichlet series. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Real (exp)
open scoped Real

namespace HilbertPolya.Spectral.Translation.Theta

/-- First use t = exp(2x), retaining the rate r in the Gamma integral. -/
private theorem exp_integral {w : ℂ} (hw : 0 < w.re) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, Complex.exp (w*x - r * (exp (2*x) : ℂ))) =
      (1 / (r : ℂ)) ^ (w/2) * Complex.Gamma (w/2) / 2 := by
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (w/2 - 1) * Complex.exp (-(r * (t : ℂ)))
  have h : (∫ t in Ioi 0, g t) = (1 / (r : ℂ)) ^ (w/2) * Complex.Gamma (w/2) :=
    Complex.integral_cpow_mul_exp_neg_mul_Ioi (by simpa using hw) hr
  have he (x : ℝ) : Complex.exp (w*x - r * (exp (2*x) : ℂ)) =
      exp (2*x) • g (exp (2*x)) := by
    have hn := Real.exp_pos (2*x)
    unfold g
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
      ← Complex.ofReal_log hn.le, Real.log_exp]
    nth_rw 2 [Complex.ofReal_exp]
    rw [← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [Measure.integral_comp_mul_left (fun t => exp t • g (exp t)) 2, integral_comp_exp, h,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Complex.real_smul]
  push_cast
  ring

/-- Split the positive real rate without a branch choice for arbitrary complex bases. -/
private theorem rate_factor (w : ℂ) (n : ℕ) :
    (1 / ((π * ((n : ℝ)+1)^2 : ℝ) : ℂ)) ^ (w/2) =
      (π : ℂ) ^ (-w/2) * (1 / ((n : ℂ)+1) ^ w) := by
  have hs : (((n : ℂ)+1)^2) ^ (w/2) = ((n : ℂ)+1) ^ w := by
    have h := Complex.natCast_cpow_natCast_mul (n+1) 2 (w/2)
    push_cast at h
    rw [show (2 : ℂ) * (w/2) = w by ring] at h
    exact h.symm
  rw [one_div, Complex.inv_cpow_ofReal_nonneg (by positivity), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (sq_nonneg _), neg_div, Complex.cpow_neg]
  push_cast
  rw [hs, mul_inv_rev, one_div, mul_comm]

theorem integral_gaussianMode {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    (∫ x, gaussianMode w n x) =
      ((π : ℂ) ^ (-w/2) * Complex.Gamma (w/2) / 2) * (1 / ((n : ℂ)+1) ^ w) := by
  unfold gaussianMode v
  simp_rw [Complex.ofReal_mul (π * ((n : ℝ)+1)^2)]
  rw [exp_integral hw (by positivity), rate_factor]
  ring

/-- Dirichlet series with the index starting at one. -/
theorem hasSum_dirichlet {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ)+1) ^ w) (riemannZeta w) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  apply Summable.hasSum
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hw)

theorem hasSum_gaussian_gamma {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n => ∫ x, gaussianMode w n x)
      ((π : ℂ) ^ (-w/2) * Complex.Gamma (w/2) / 2 * riemannZeta w) :=
  ((hasSum_dirichlet hw).mul_left _).congr_fun
    (fun n => integral_gaussianMode (zero_lt_one.trans hw) n)

/-- The subtracted theta integral in §2.1 includes both signs of each mode. -/
theorem integral_subTheta_eq_gamma {w : ℂ} (hw : 1 < w.re) :
    (∫ x, tilt (w-1/2) subTheta x) =
      (π : ℂ) ^ (-w/2) * Complex.Gamma (w/2) * riemannZeta w := by
  have h := (hasSum_integral_gaussianMode hw).unique (hasSum_gaussian_gamma hw)
  linear_combination 2 * h

theorem integral_K_eq_xi {w : ℂ} (hw : 1 < w.re) :
    (∫ x : ℝ, K x * Complex.exp ((w-1/2)*x)) = Arithmetic.xi w := by
  have h₁ : w ≠ 1 := ne_of_apply_ne Complex.re (by simpa using hw.ne')
  rw [integral_K_parts hw, integral_subTheta_eq_gamma hw,
    Arithmetic.xi_eq_zeta (zero_lt_one.trans hw) h₁]
  ring

/-- The positive Fourier sign puts the initial domain below Im z = -1/2. -/
theorem integral_K_eq_Xi_of_im_lt {z : ℂ} (hz : z.im < -1/2) :
    (∫ x : ℝ, K x * Complex.exp (Complex.I*z*x)) = Arithmetic.Xi z := by
  have hw : 1 < (1/2 + Complex.I*z).re := by
    norm_num [Complex.mul_re]
    linarith
  simpa only [Arithmetic.Xi, add_sub_cancel_left] using integral_K_eq_xi hw

#check integral_gaussianMode
#print axioms integral_gaussianMode
#check hasSum_dirichlet
#print axioms hasSum_dirichlet
#check hasSum_gaussian_gamma
#print axioms hasSum_gaussian_gamma
#check integral_subTheta_eq_gamma
#print axioms integral_subTheta_eq_gamma
#check integral_K_eq_xi
#print axioms integral_K_eq_xi
#check integral_K_eq_Xi_of_im_lt
#print axioms integral_K_eq_Xi_of_im_lt

end HilbertPolya.Spectral.Translation.Theta
