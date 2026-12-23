import Spectral.RightLine

/-! Exchange the Euler series on Re w = 2 with the normalized line integral. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic
open scoped Real

/-- The height changes only the phase of each Euler term. Thus summability
at height zero suffices for every integrable test on the line. -/
theorem line_exchange (F : ℝ → ℂ) (hF : Integrable F)
    (hs : Summable (fun n => eulerTerm n 0)) :
    Integrable (fun t => F t * ∑' n, eulerTerm n t) ∧
    HasSum (fun n => lineIntegral (fun t => F t * eulerTerm n t))
      (lineIntegral (fun t => F t * ∑' n, eulerTerm n t)) := by
  have hn (n : ℕ) (t : ℝ) : ‖eulerTerm n t‖ = ‖eulerTerm n 0‖ := by
    simp only [eulerTerm, norm_mul, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, line,
      Complex.add_re, Complex.I_re, zero_mul]
  have hc (n : ℕ) : Continuous (eulerTerm n) := by
    unfold eulerTerm line
    fun_prop
  have hnorm := hs.norm
  constructor
  · have hcont := continuous_tsum hc hnorm (fun n t => (hn n t).le)
    refine hF.mul_bdd (c := ∑' n, ‖eulerTerm n 0‖) hcont.aestronglyMeasurable ?_
    refine ae_of_all _ fun t => ?_
    have ht : Summable (fun n => ‖eulerTerm n t‖) := by
      simpa only [hn] using hnorm
    simpa only [hn] using norm_tsum_le_tsum_norm ht
  · have hi (n : ℕ) : Integrable (fun t => F t * eulerTerm n t) :=
      hF.mul_bdd (hc n).aestronglyMeasurable (ae_of_all _ fun t => (hn n t).le)
    have hsum : Summable (fun n => ∫ t : ℝ, ‖F t * eulerTerm n t‖) := by
      simp only [norm_mul, hn, integral_mul_const]
      exact hnorm.mul_left _
    simpa only [tsum_mul_left, lineIntegral] using
      (hasSum_integral_of_summable_integral_norm hi hsum).div_const (2 * (π : ℂ))

#check line_exchange
#print axioms line_exchange
end HilbertPolya.Spectral.PrimeBands
