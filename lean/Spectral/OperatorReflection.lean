import Spectral.OperatorThetaDerivative
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Gaussian Poisson reflection for the actual integer theta series. The zero
mode is subtracted only after reflection of the full series. -/

set_option autoImplicit false
noncomputable section
open Real (exp)
open scoped Real

namespace HilbertPolya.Spectral.Translation.Theta

private theorem theta_as_gaussian (x : ℝ) :
    theta x = exp (x/2) * ∑' k : ℤ, exp (-π * exp (2*x) * (k : ℝ)^2) := by
  unfold theta
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  ring

theorem theta_neg (x : ℝ) : theta (-x) = theta x := by
  have h := Real.tsum_exp_neg_mul_int_sq (Real.exp_pos (2*x))
  rw [← Real.exp_mul, show 2*x*(1/2) = x by ring, one_div, ← Real.exp_neg] at h
  rw [theta_as_gaussian, theta_as_gaussian x, h, ← mul_assoc, ← Real.exp_add,
    show x/2 + -x = -x/2 by ring, mul_neg, Real.exp_neg (2*x), ← div_eq_mul_inv]

theorem deriv_theta_neg (x : ℝ) : deriv theta (-x) = -deriv theta x := by
  have h := deriv_comp_neg theta x
  rw [show (fun y => theta (-y)) = theta from funext theta_neg] at h
  rw [h, neg_neg]

theorem deriv2_theta_neg (x : ℝ) :
    deriv (deriv theta) (-x) = deriv (deriv theta) x := by
  have h := deriv_comp_neg (deriv theta) x
  rw [show (fun y => deriv theta (-y)) = -deriv theta from funext deriv_theta_neg,
    deriv.neg] at h
  exact neg_injective h.symm

/-- Formula (1.1) including the negative half-line and the origin. -/
theorem kernel_eq_theta_all (x : ℝ) :
    kernel x = 1/2 * (deriv (deriv theta) x - 1/4 * theta x) := by
  rcases le_total 0 x with hx | hx
  · exact kernel_eq_theta hx
  simpa only [kernel_neg, deriv2_theta_neg, theta_neg] using
    kernel_eq_theta (neg_nonneg.mpr hx)

private theorem mode_control {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖mode n x‖ ≤ pair n x ∧ ‖modeD n x‖ ≤ pair n x := by
  have hv : 2 ≤ v n x := by
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hsq : 1 ≤ ((n : ℝ)+1)^2 := by nlinarith
    exact (Real.two_le_pi.trans (le_mul_of_one_le_right Real.pi_pos.le hsq)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by linarith)))
  have hp : 2 * v n x ≤ 4 * v n x ^ 2 - 6 * v n x := by nlinarith
  have hm : 0 < mode n x := Real.exp_pos _
  have he : pair n x = (4 * v n x ^ 2 - 6 * v n x) * mode n x := by
    rw [← modeDD_sub, modeDD]
    ring
  rw [he, modeD, norm_mul, Real.norm_eq_abs, abs_of_pos hm, Real.norm_eq_abs]
  exact ⟨le_mul_of_one_le_left hm.le (by linarith),
    mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hm.le⟩

private theorem bounded_sum {x : ℝ} (hx : 0 ≤ x) {f : ℕ → ℝ}
    (hf : Summable f) (h : ∀ n, ‖f n‖ ≤ pair n x) : |∑' n, f n| ≤ 128 := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' n, pair n x := hf.norm.tsum_le_tsum h (summable_pair hx)
    _ = kernel x := (hasSum_kernel hx).tsum_eq
    _ ≤ _ := (kernel_bound x).trans (mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x, Real.exp_pos (2*|x|)])))

/-- The two negative-end estimates of §2.1 with one constant for all x ≤ 0. -/
theorem subtracted_bounds {x : ℝ} (hx : x ≤ 0) :
    |theta x - exp (x/2)| ≤ 258 * exp (-x/2) ∧
    |deriv (fun y : ℝ => theta y - exp (y/2)) x| ≤ 258 * exp (-x/2) := by
  have h := neg_nonneg.mpr hx
  have h₀ := abs_le.mp (bounded_sum h (summable_modes (-x)).1 (fun n => (mode_control h n).1))
  have h₁ := abs_le.mp (bounded_sum h (summable_modes (-x)).2.1 (fun n => (mode_control h n).2))
  have he : 1 ≤ exp (-x/2) := Real.one_le_exp_iff.mpr (by linarith)
  have hl : exp (x/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ht : theta x = exp (-x/2) + 2 * ∑' n, mode n (-x) :=
    (theta_neg x).symm.trans (theta_eq_modes (-x))
  have hd := (hasDerivAt_theta (-x)).deriv
  rw [deriv_theta_neg] at hd
  have hz := ((hasDerivAt_id' x).div_const 2).exp
  rw [ht, deriv_fun_sub (hasDerivAt_theta x).differentiableAt hz.differentiableAt, hz.deriv]
  constructor <;> rw [abs_le] <;> constructor <;> linarith [Real.exp_pos (x/2)]

#check theta_neg
#print axioms theta_neg
#check deriv_theta_neg
#print axioms deriv_theta_neg
#check deriv2_theta_neg
#print axioms deriv2_theta_neg
#check kernel_eq_theta_all
#print axioms kernel_eq_theta_all
#check subtracted_bounds
#print axioms subtracted_bounds

end HilbertPolya.Spectral.Translation.Theta
