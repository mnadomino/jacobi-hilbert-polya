import Spectral.WindowTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Weighted first and second derivatives of the translated Gaussian window.
Differentiation of the window uses only the two endpoints. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory
open scoped Real

private def density (v x : ℝ) : ℝ :=
  Real.exp (-(x^2) / (2*v)) / Real.sqrt (2 * π * v)

private def endpoint (v a x : ℝ) : ℝ := Real.exp (-x/2) * density v (x-a)

private theorem exponent_bound {v : ℝ} (hv : 0 < v) (a x : ℝ) :
    |x| + (-x/2) + (-(x-a)^2 / (2*v)) ≤
      (9*v + a^2 / (2*v)) + -(1 / (8*v)) * x^2 := by
  field_simp
  nlinarith [sq_nonneg (x-2*a), sq_nonneg (|x|-6*v), sq_abs x,
    mul_le_mul_of_nonneg_left (neg_le_abs x) hv.le]

/-- The Gaussian absorbs both the weight and the half-density. The affine
factor also covers the derivative of each endpoint. -/
private theorem weighted_affine {v : ℝ} (hv : 0 < v) (a c d : ℝ) :
    weightedL1 (fun x => (c*x+d) * endpoint v a x) := by
  let C := 9*v + a^2 / (2*v)
  let b := 1 / (8*v)
  let D := Real.sqrt (2 * π * v)
  have hb : 0 < b := by unfold b; positivity
  have hg : Integrable (fun x : ℝ => (c*x+d) * (Real.exp (C + -b * x^2) / D)) := by
    convert ((((integrable_mul_exp_neg_mul_sq hb).const_mul c).add
      ((integrable_exp_neg_mul_sq hb).const_mul d)).const_mul (Real.exp C)).div_const D using 1
    ext x
    rw [Real.exp_add, Pi.add_apply]
    ring
  unfold weightedL1 endpoint density
  apply hg.mono
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  apply Filter.Eventually.of_forall
  intro x
  change ‖Real.exp |x| * ((c*x+d) * (Real.exp (-x/2) *
    (Real.exp (-(x-a)^2 / (2*v)) / D)))‖ ≤ _
  rw [mul_left_comm, ← mul_assoc (Real.exp |x|), ← mul_div_assoc, ← Real.exp_add,
    ← Real.exp_add, norm_mul, norm_mul, norm_div, norm_div,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (exponent_bound hv a x)) (norm_nonneg _)) (norm_nonneg _)

private theorem endpoint_deriv (v a x : ℝ) :
    HasDerivAt (endpoint v a) ((-(1/v)*x + (a/v - 1/2)) * endpoint v a x) x := by
  have h := (((hasDerivAt_id' x).neg.div_const 2).exp).fun_mul
    ((((((hasDerivAt_id' x).sub_const a).pow 2).neg.div_const (2*v)).exp).div_const
      (Real.sqrt (2 * π * v)))
  unfold endpoint density
  convert h using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

private theorem kernel_deriv (q J : ℕ) (T y x : ℝ) :
    HasDerivAt (fun t => kernel q J T (t-y))
      (density (bandVariance J * T) (x-y) -
       density (bandVariance J * T) (x-(y+Real.log q))) x := by
  let v := bandVariance J * T
  let F := fun u => ∫ t in (0:ℝ)..u, density v t
  have hc : Continuous (density v) := by unfold density; fun_prop
  have hF (a : ℝ) : HasDerivAt (fun t => F (t-a)) (density v (x-a)) x := by
    simpa only [Function.comp_def, mul_one] using
      (hc.integral_hasStrictDerivAt 0 (x-a)).hasDerivAt.comp x
        ((hasDerivAt_id' x).sub_const a)
  have heq : (fun t => kernel q J T (t-y)) = fun t => F (t-y) - F (t-(y+Real.log q)) := by
    funext t
    change (∫ z in (0 : ℝ)..Real.log q, density v (t-y-z)) = _
    unfold F
    rw [intervalIntegral.integral_comp_sub_left, sub_zero, ← sub_sub,
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
  rw [heq]
  exact (hF y).fun_sub (hF (y+Real.log q))

private theorem test_deriv (q J : ℕ) (T y x : ℝ) :
    HasDerivAt (test q J T y)
      (endpoint (bandVariance J * T) y x -
       endpoint (bandVariance J * T) (y+Real.log q) x - 1/2 * test q J T y x) x := by
  have h := ((hasDerivAt_id' x).neg.div_const 2).exp.fun_mul (kernel_deriv q J T y x)
  unfold test endpoint
  convert h using 1
  simp only [Pi.neg_apply]
  ring

private theorem weighted_combination {f g h : ℝ → ℝ}
    (hf : weightedL1 f) (hg : weightedL1 g) (hh : weightedL1 h) :
    weightedL1 (fun x => f x - g x - 1/2 * h x) := by
  unfold weightedL1 at *
  convert (hf.sub hg).sub (hh.const_mul (1/2)) using 1
  ext x
  simp only [Pi.sub_apply]
  ring

private theorem endpoint_facts {v : ℝ} (hv : 0 < v) (a : ℝ) :
    Differentiable ℝ (endpoint v a) ∧ weightedL1 (endpoint v a) ∧
      weightedL1 (deriv (endpoint v a)) := by
  refine ⟨fun x => (endpoint_deriv v a x).differentiableAt, ?_, ?_⟩
  · simpa only [zero_mul, zero_add, one_mul] using weighted_affine hv a 0 1
  · rw [show deriv (endpoint v a) = _ from funext fun x => (endpoint_deriv v a x).deriv]
    exact weighted_affine hv a _ _

/-- Admissibility reduces to weighted integrability of the undifferentiated test.
The endpoint calculation works for arbitrary oriented intervals. -/
theorem test_admissible {q J : ℕ} {T : ℝ} (hq : q.Prime) (hT : 0 < T) (y : ℝ) :
    admissible (test q J T y) := by
  have hw := test_weighted (J := J) hq hT y
  let v := bandVariance J * T
  have hv : 0 < v := mul_pos (bandVariance_pos J) hT
  let z := y + Real.log q
  obtain ⟨hy, wy, dy⟩ := endpoint_facts hv y
  obtain ⟨hz, wz, dz⟩ := endpoint_facts hv z
  have hf : Differentiable ℝ (test q J T y) :=
    fun x => (test_deriv q J T y x).differentiableAt
  have h₁ : deriv (test q J T y) =
      fun x => endpoint v y x - endpoint v z x - 1/2 * test q J T y x :=
    funext fun x => (test_deriv q J T y x).deriv
  have w₁ : weightedL1 (deriv (test q J T y)) := by
    rw [h₁]
    exact weighted_combination wy wz hw
  have h₂ (x : ℝ) : HasDerivAt (deriv (test q J T y))
      (deriv (endpoint v y) x - deriv (endpoint v z) x - 1/2 * deriv (test q J T y) x) x := by
    nth_rw 1 [h₁]
    exact ((hy x).hasDerivAt.fun_sub (hz x).hasDerivAt).fun_sub
      ((hf x).hasDerivAt.const_mul (1/2))
  refine ⟨hf, fun x => (h₂ x).differentiableAt, hw, w₁, ?_⟩
  rw [show deriv (deriv (test q J T y)) = _ from funext fun x => (h₂ x).deriv]
  exact weighted_combination dy dz w₁

#check test_admissible
#print axioms test_admissible
end HilbertPolya.Spectral.PrimeBands
