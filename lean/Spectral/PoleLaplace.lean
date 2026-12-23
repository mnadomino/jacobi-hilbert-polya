import Spectral.RightLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Laplace inversion of the rational terms on the upward vertical line. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic
open scoped Real

/-- A single reciprocal on the line, with the same normalization on both sides. -/
theorem laplace_line (F : ℝ → ℂ) (hF : Integrable F) (a : ℝ) (ha : 0 < a) :
    Integrable (fun t : ℝ => F t * (1 / ((a:ℂ)+Complex.I*t))) ∧
    lineIntegral (fun t : ℝ => F t * (1 / ((a:ℂ)+Complex.I*t))) =
      ∫ x in Set.Ioi (0:ℝ), lineIntegral (fun t => F t * wave x t) *
        (Real.exp (-a*x) : ℂ) := by
  let K (t x : ℝ) := F t * Complex.exp (-((a:ℂ) + Complex.I*t) * x)
  have hK : Integrable (Function.uncurry K)
      (volume.prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
    have hdecay := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
    refine (hF.norm.mul_prod hdecay).mono' ?_ ?_
    · unfold Function.uncurry K
      exact hF.aestronglyMeasurable.comp_fst.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards with p
      simp [Function.uncurry, K, Complex.norm_exp]
  have hs (t : ℝ) : (∫ x in Set.Ioi (0:ℝ), K t x) =
      F t * (1 / ((a:ℂ) + Complex.I*t)) := by
    have hn : (-((a:ℂ) + Complex.I*t)).re < 0 := by simpa using ha
    unfold K
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hn, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, neg_div_neg_eq]
  simp_rw [← hs]
  refine ⟨hK.integral_prod_left, ?_⟩
  unfold lineIntegral
  rw [integral_integral_swap hK, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  have hw (t : ℝ) : K t x = F t * wave x t * (Real.exp (-a*x) : ℂ) := by
    unfold K wave
    rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  simp_rw [hw]
  rw [integral_mul_const, div_mul_eq_mul_div]

#check laplace_line
#print axioms laplace_line
end HilbertPolya.Spectral.PrimeBands
