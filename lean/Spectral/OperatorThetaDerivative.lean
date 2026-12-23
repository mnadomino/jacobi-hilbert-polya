import Spectral.OperatorTheta
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Two derivatives of the unreflected theta series in the translation quotient.
The identification with the reflected kernel only uses x ≥ 0. -/

set_option autoImplicit false
noncomputable section
open Real (exp)
open scoped Real
open Set

namespace HilbertPolya.Spectral.Translation.Theta

/-- One of the two equal modes at ±(n+1), before applying the operator. -/
def mode (n : ℕ) (x : ℝ) := exp (x/2 - v n x)

def modeD (n : ℕ) (x : ℝ) := (1/2 - 2 * v n x) * mode n x

def modeDD (n : ℕ) (x : ℝ) := (4 * v n x ^ 2 - 6 * v n x + 1/4) * mode n x

private theorem hasDerivAt_v (n : ℕ) (x : ℝ) : HasDerivAt (v n) (2 * v n x) x := by
  have h := (((hasDerivAt_id' x).const_mul 2).exp).const_mul (π * ((n : ℝ)+1)^2)
  unfold v
  convert h using 1
  ring

theorem hasDerivAt_mode (n : ℕ) (x : ℝ) : HasDerivAt (mode n) (modeD n x) x := by
  have h := (((hasDerivAt_id' x).div_const 2).sub (hasDerivAt_v n x)).exp
  unfold modeD mode
  convert h using 1
  exact mul_comm _ _

theorem hasDerivAt_modeD (n : ℕ) (x : ℝ) : HasDerivAt (modeD n) (modeDD n x) x := by
  have h := (((hasDerivAt_v n x).const_mul 2).const_sub (1/2)).mul (hasDerivAt_mode n x)
  unfold modeDD modeD
  convert h using 1
  unfold modeD
  ring

theorem modeDD_sub (n : ℕ) (x : ℝ) : modeDD n x - 1/4 * mode n x = pair n x := by
  unfold modeDD mode pair
  rw [sub_eq_add_neg (x/2), Real.exp_add]
  ring

private def major (a : ℝ) (n : ℕ) := 64 * exp (-exp (2*a)/4) ^ n

private theorem summable_major (a : ℝ) : Summable (major a) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos (2*a)] :
      -exp (2*a)/4 < 0))).mul_left 64

private theorem v_ge (n : ℕ) (x : ℝ) : ((n : ℝ) + 1) * exp (2*x) ≤ v n x := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  unfold v
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ 2 * ((n : ℝ) + 1)^2 := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg _)

/-- A common geometric majorant on each ray, including for the second derivative. -/
private theorem bound {a x : ℝ} (hx : a ≤ x) (n : ℕ) (p : ℝ)
    (hp : |p| ≤ 4 * (v n x + 1)^2) : ‖p * mode n x‖ ≤ major a n := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hv := v_ge n x
  have he : exp (2*x) ≤ v n x := by nlinarith [Real.exp_pos (2*x)]
  have h0 := (Real.exp_pos _).le.trans he
  have ha : (n : ℝ) * exp (2*a) ≤ v n x :=
    le_trans (mul_le_mul (by linarith : (n : ℝ) ≤ n+1)
      (Real.exp_le_exp.mpr (by linarith : 2*a ≤ 2*x)) (Real.exp_pos _).le
      (by positivity)) hv
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ v n x + 1)
    (by linarith [Real.add_one_le_exp (v n x/4)] : v n x + 1 ≤ 4 * exp (v n x/4)) 2
  rw [mul_pow, sq (exp _), ← Real.exp_add] at hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < mode n x from Real.exp_pos _)]
  calc
    _ ≤ (64 * exp (v n x/4 + v n x/4)) * exp (x/2 - v n x) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 64 * exp (v n x/4 + v n x/4 + (x/2 - v n x)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ 64 * exp ((n : ℝ) * (-exp (2*a)/4)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (2*x)]))
        (by norm_num)
    _ = _ := by rw [Real.exp_nat_mul]; rfl

private theorem bounds {a x : ℝ} (hx : a ≤ x) (n : ℕ) :
    ‖mode n x‖ ≤ major a n ∧ ‖modeD n x‖ ≤ major a n ∧ ‖modeDD n x‖ ≤ major a n := by
  have h0 : 0 ≤ v n x := by unfold v; positivity
  refine ⟨?_, bound hx n _ ?_, bound hx n _ ?_⟩
  · simpa only [one_mul] using bound hx n 1 (by rw [abs_one]; nlinarith)
  · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem summable_modes (x : ℝ) :
    Summable (fun n => mode n x) ∧ Summable (fun n => modeD n x) ∧
      Summable (fun n => modeDD n x) :=
  ⟨.of_norm_bounded (summable_major x) (fun n => (bounds le_rfl n).1),
   .of_norm_bounded (summable_major x) (fun n => (bounds le_rfl n).2.1),
   .of_norm_bounded (summable_major x) (fun n => (bounds le_rfl n).2.2)⟩

theorem hasDerivAt_modes (x : ℝ) :
    HasDerivAt (fun y => ∑' n, mode n y) (∑' n, modeD n x) x := by
  have hx : x ∈ Ioi (x-1) := by simp
  exact hasDerivAt_tsum_of_isPreconnected (summable_major (x-1)) isOpen_Ioi
    isPreconnected_Ioi (fun n y _ => hasDerivAt_mode n y)
    (fun n _ h => (bounds (le_of_lt h) n).2.1) hx (summable_modes x).1 hx

theorem hasDerivAt_modesD (x : ℝ) :
    HasDerivAt (fun y => ∑' n, modeD n y) (∑' n, modeDD n x) x := by
  have hx : x ∈ Ioi (x-1) := by simp
  exact hasDerivAt_tsum_of_isPreconnected (summable_major (x-1)) isOpen_Ioi
    isPreconnected_Ioi (fun n y _ => hasDerivAt_modeD n y)
    (fun n _ h => (bounds (le_of_lt h) n).2.2) hx (summable_modes x).2.1 hx

/-- The full Gaussian series in the parentheses of the kernel formula. -/
def theta (x : ℝ) : ℝ :=
  exp (x/2) * ∑' k : ℤ, exp (-(π * (k : ℝ)^2 * exp (2*x)))

private theorem hasSum_integer_modes (x : ℝ) :
    HasSum (fun k : ℤ => exp (x/2) * exp (-(π * (k : ℝ)^2 * exp (2*x))))
      (exp (x/2) + 2 * ∑' n, mode n x) := by
  let f := fun k : ℤ => exp (x/2) * exp (-(π * (k : ℝ)^2 * exp (2*x)))
  have h := (summable_modes x).1.hasSum
  have hp : HasSum (fun n : ℕ => f (n + 1 : ℕ)) (∑' n, mode n x) := by
    refine h.congr_fun fun n => ?_
    simp [mode, v, f, sub_eq_add_neg, Real.exp_add]
  have hn : HasSum (fun n : ℕ => f (-(n + 1))) (∑' n, mode n x) := by
    refine h.congr_fun fun n => ?_
    simp [mode, v, f, sub_eq_add_neg, Real.exp_add]
    ring
  have hz := (hasSum_nat_add_iff (f := fun n : ℕ => f n) 1).mp hp
  have h0 : (∑ i ∈ Finset.range 1, f (i : ℕ)) = exp (x/2) := by simp [f]
  rw [h0] at hz
  rw [two_mul (∑' n, mode n x), ← add_assoc, add_comm (exp (x/2))]
  exact HasSum.of_nat_of_neg_add_one (f := f) hz hn

theorem summable_theta (x : ℝ) :
    Summable (fun k : ℤ => exp (-(π * (k : ℝ)^2 * exp (2*x)))) := by
  simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero (x/2)), one_mul] using
    (hasSum_integer_modes x).summable.mul_left (exp (x/2))⁻¹

theorem theta_eq_modes (x : ℝ) : theta x = exp (x/2) + 2 * ∑' n, mode n x := by
  rw [theta, ← tsum_mul_left]
  exact (hasSum_integer_modes x).tsum_eq

private theorem zero_mode (x : ℝ) :
    HasDerivAt (fun y : ℝ => exp (y/2)) (exp (x/2) * (1/2)) x :=
  ((hasDerivAt_id' x).div_const 2).exp

theorem hasDerivAt_theta (x : ℝ) :
    HasDerivAt theta (exp (x/2) * (1/2) + 2 * ∑' n, modeD n x) x := by
  rw [show theta = _ from funext theta_eq_modes]
  exact (zero_mode x).add ((hasDerivAt_modes x).const_mul 2)

theorem hasDerivAt_deriv_theta (x : ℝ) :
    HasDerivAt (deriv theta) (exp (x/2) * (1/4) + 2 * ∑' n, modeDD n x) x := by
  rw [show deriv theta = _ from funext fun y => (hasDerivAt_theta y).deriv]
  have h := (zero_mode x).mul_const (1/2)
  rw [mul_assoc, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at h
  exact h.add ((hasDerivAt_modesD x).const_mul 2)

/-- The zero mode cancels. Each pair of nonzero modes cancels the outer factor 1/2.
No reflection principle is needed on this half-line. -/
theorem kernel_eq_theta {x : ℝ} (hx : 0 ≤ x) :
    kernel x = 1/2 * (deriv (deriv theta) x - 1/4 * theta x) := by
  have h := (summable_modes x).2.2.hasSum.sub ((summable_modes x).1.hasSum.mul_left (1/4))
  have hp : HasSum (fun n => pair n x) ((∑' n, modeDD n x) - 1/4 * ∑' n, mode n x) :=
    h.congr_fun fun n => (modeDD_sub n x).symm
  rw [(hasSum_kernel hx).unique hp, (hasDerivAt_deriv_theta x).deriv, theta_eq_modes]
  ring

#check hasDerivAt_mode
#print axioms hasDerivAt_mode
#check hasDerivAt_modeD
#print axioms hasDerivAt_modeD
#check modeDD_sub
#print axioms modeDD_sub
#check summable_modes
#print axioms summable_modes
#check hasDerivAt_modes
#print axioms hasDerivAt_modes
#check hasDerivAt_modesD
#print axioms hasDerivAt_modesD
#check summable_theta
#print axioms summable_theta
#check theta_eq_modes
#print axioms theta_eq_modes
#check hasDerivAt_theta
#print axioms hasDerivAt_theta
#check hasDerivAt_deriv_theta
#print axioms hasDerivAt_deriv_theta
#check kernel_eq_theta
#print axioms kernel_eq_theta

end HilbertPolya.Spectral.Translation.Theta
