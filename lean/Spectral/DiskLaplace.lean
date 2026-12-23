import Spectral.DiskData

/-! Laplace inversion for a complex displacement from the right edge. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology

/-- The real part controls Fubini, while the whole displacement appears
in the exponential after Fourier inversion. -/
theorem laplace_line_complex (F : ℝ → ℂ) (hF : Integrable F) (a : ℂ) (ha : 0 < a.re) :
    Integrable (fun t : ℝ => F t * (1 / (a + Complex.I*t))) ∧
    lineIntegral (fun t : ℝ => F t * (1 / (a + Complex.I*t))) =
      ∫ x in Set.Ioi (0:ℝ), lineIntegral (fun t => F t * wave x t) *
        Complex.exp (-a*x) := by
  let K (t x : ℝ) := F t * Complex.exp (-(a + Complex.I*t) * x)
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
      F t * (1 / (a + Complex.I*t)) := by
    have hn : (-(a + Complex.I*t)).re < 0 := by simpa using ha
    unfold K
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hn, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, neg_div_neg_eq]
  simp_rw [← hs]
  refine ⟨hK.integral_prod_left, ?_⟩
  unfold lineIntegral
  rw [integral_integral_swap hK, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  have hw (t : ℝ) : K t x = F t * wave x t * Complex.exp (-a*x) := by
    unfold K wave
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hw]
  rw [integral_mul_const, div_mul_eq_mul_div]

#check laplace_line_complex
#print axioms laplace_line_complex
end HilbertPolya.Spectral.PrimeBands
