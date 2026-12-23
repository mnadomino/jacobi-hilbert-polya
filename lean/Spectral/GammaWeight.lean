import Spectral.DigammaGrowth
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The real multiplier with Lebesgue measure in the angular frequency. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set
open scoped Real

def gammaWeight (t : ℝ) :=
  ((Complex.digamma (1/4+Complex.I*t/2)).re - Real.log π) / (2*π)

theorem gammaWeight_continuous : Continuous gammaWeight := by
  have ho : IsOpen {s : ℂ | 0 < s.re} :=
    Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := by
    intro z hz
    change 0 < z.re at hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m h
    rw [h,Complex.neg_re,Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have hc : Continuous (fun t : ℝ => Complex.digamma (1/4+Complex.I*t/2)) := by
    let w : ℝ → ℂ := fun t => 1/4+Complex.I*t/2
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have ht : 0 < (w t).re := by norm_num [w,Complex.div_re]
    have h := ho.mem_nhds ht
    have hf : ContinuousAt Complex.digamma (w t) :=
      ((hd.deriv ho).continuousOn.continuousAt h).div (hd.continuousOn.continuousAt h)
        (Complex.Gamma_ne_zero_of_re_pos ht)
    exact hf.comp (show Continuous w by unfold w; fun_prop).continuousAt
  exact ((Complex.continuous_re.comp hc).sub continuous_const).div_const _

theorem weight_of_growth
    (growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖Complex.digamma (1/4+Complex.I*t/2)‖ ≤
      C * Real.exp (π * |t|)) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => |gammaWeight t| * Real.exp (-b*t^2)) := by
  obtain ⟨C,hC,h⟩ := growth
  have aux : Integrable (fun t : ℝ => Real.exp (π * |t|) * Real.exp (-b*t^2)) := by
    refine ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul
      (Real.exp (π^2/(2*b)))).mono' (by fun_prop) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),← Real.exp_add,← Real.exp_add,
      Real.exp_le_exp]
    field_simp
    nlinarith [sq_nonneg (π-b*|t|),sq_abs t,show (b*|t|)^2 = b^2*t^2 by rw [mul_pow,sq_abs]]
  refine (((aux.const_mul C).add ((integrable_exp_neg_mul_sq hb).const_mul
    |Real.log π|)).div_const (2*π)).mono' ?_ ?_
  · have := gammaWeight_continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),gammaWeight,abs_div,
    abs_of_pos (by positivity : 0 < 2*π),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Pi.add_apply,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (add_le_add_left ((Complex.abs_re_le_norm _).trans (h t)) _)

theorem gamma_integrable :
    Integrable (fun t : ℝ => |gammaWeight t| * Real.exp (-(t^2)/2)) := by
  convert weight_of_growth digamma_growth (show (0:ℝ) < 1/2 by norm_num) using 1
  ext t
  ring_nf

#print axioms gamma_integrable
#print axioms gammaWeight_continuous
#print axioms weight_of_growth
end HilbertPolya.Spectral.PrimeBands
