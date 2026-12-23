import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The pairs ±(n+1) of the displayed series in the translation quotient.
We extend the formula from x ≥ 0 by reflection before taking the sum. -/

set_option autoImplicit false
noncomputable section
open Real (exp)
open scoped Real

namespace HilbertPolya.Spectral.Translation.Theta

def v (n : ℕ) (x : ℝ) : ℝ := π * ((n : ℝ) + 1)^2 * exp (2*x)

def pair (n : ℕ) (x : ℝ) : ℝ :=
  exp (x/2) * (4 * v n x ^ 2 - 6 * v n x) * exp (-v n x)

def kernel (x : ℝ) : ℝ := ∑' n : ℕ, pair n |x|

theorem kernel_neg (x : ℝ) : kernel (-x) = kernel x := by simp only [kernel, abs_neg]

private theorem v_lower (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2 * exp (2*x) + 2 * n ≤ v n x := by
  have he : 1 ≤ exp (2*x) := Real.one_le_exp_iff.mpr (by linarith)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  unfold v
  calc
    _ ≤ 2 * ((n : ℝ) + 1)^2 * exp (2*x) := by
      nlinarith [mul_nonneg hn (sub_nonneg.mpr he), mul_nonneg (sq_nonneg (n : ℝ))
        (Real.exp_pos (2*x)).le]
    _ ≤ _ := by gcongr; exact Real.two_le_pi

theorem pair_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < pair n x := by
  have hv : 2 ≤ v n x := by
    linarith [v_lower n hx, Real.add_one_le_exp (2*x), Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < 4 * v n x ^ 2 - 6 * v n x := by nlinarith
  exact mul_pos (mul_pos (Real.exp_pos _) hp) (Real.exp_pos _)

private theorem absorb {a : ℝ} (ha : 0 ≤ a) : 4 * a^2 - 6 * a ≤ 64 * exp (a/2) := by
  have h : a/4 ≤ exp (a/4) := by linarith [Real.add_one_le_exp (a/4)]
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (exp _), ← Real.exp_add, show a/4 + a/4 = a/2 by ring] at hh
  linarith

/-- A summable bound retaining both half of the Gaussian in exp(x)
and the factor that cancels the square root of the Hilbert weight. -/
theorem pair_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    pair n x ≤ (64 * exp (-1) ^ n) * exp (-x - exp (2*x)/2) := by
  have hv := v_lower n hx
  have h0 : 0 ≤ v n x := by
    linarith [Real.exp_pos (2*x), Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ exp (x/2) * (64 * exp (v n x/2)) * exp (-v n x) := by
      unfold pair
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (absorb h0) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = 64 * exp (x/2 + v n x/2 + -v n x) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ 64 * exp ((n : ℝ) * (-1) + (-x - exp (2*x)/2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have he := pow_le_pow_left₀ (by linarith : 0 ≤ x+1) (Real.add_one_le_exp x) 2
      rw [sq (exp _), ← Real.exp_add, ← two_mul] at he
      nlinarith [sq_nonneg (x - 1/2)]
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, mul_assoc]

private theorem majorant : Summable (fun n : ℕ => 64 * exp (-1) ^ n) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))).mul_left _

theorem summable_pair {x : ℝ} (hx : 0 ≤ x) : Summable (fun n : ℕ => pair n x) :=
  Summable.of_nonneg_of_le (fun n => (pair_pos n hx).le)
    (fun n => pair_bound n hx) (majorant.mul_right _)

theorem hasSum_kernel {x : ℝ} (hx : 0 ≤ x) : HasSum (fun n : ℕ => pair n x) (kernel x) := by
  rw [kernel, abs_of_nonneg hx]
  exact (summable_pair hx).hasSum

theorem kernel_pos (x : ℝ) : 0 < kernel x :=
  (summable_pair (abs_nonneg x)).tsum_pos (fun n => (pair_pos n (abs_nonneg x)).le)
    0 (pair_pos 0 (abs_nonneg x))

theorem continuous_kernel : Continuous kernel := by
  unfold kernel
  apply continuous_tsum _ majorant
  · intro n x
    rw [Real.norm_eq_abs, abs_of_pos (pair_pos n (abs_nonneg x))]
    refine (pair_bound n (abs_nonneg x)).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x, Real.exp_pos (2*|x|)])
  · intro n
    unfold pair v
    fun_prop

theorem kernel_bound (x : ℝ) :
    kernel x ≤ 128 * exp (-|x| - exp (2*|x|)/2) := by
  have h := (summable_pair (abs_nonneg x)).tsum_le_tsum
    (fun n => pair_bound n (abs_nonneg x)) (majorant.mul_right _)
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have he : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 1 - exp (-1))]
  linarith

#check kernel_neg
#print axioms kernel_neg
#check pair_pos
#print axioms pair_pos
#check pair_bound
#print axioms pair_bound
#check summable_pair
#print axioms summable_pair
#check hasSum_kernel
#print axioms hasSum_kernel
#check kernel_pos
#print axioms kernel_pos
#check continuous_kernel
#print axioms continuous_kernel
#check kernel_bound
#print axioms kernel_bound

end HilbertPolya.Spectral.Translation.Theta
