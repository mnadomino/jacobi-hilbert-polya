import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Spectral pilot. Lean v4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
C594 §2, equation (3) in workstreams/2026-12-13-trace-deficit.md.
One occurrence of the opposite pair represented by s contributes one term.
The interpretation as an operator trace lies outside this scalar calculation.
-/

noncomputable section
namespace HilbertPolya.Spectral

/-- The eigenvalue b of the power limit corresponding to the inverse square. -/
def modeWeight (s : ℂ) : ℝ := (‖s‖ ^ 2)⁻¹

/-- Difference between the radial term and the real part of the original term. -/
def scalarDeficit (s : ℂ) : ℝ := modeWeight s - ((s ^ 2)⁻¹).re

theorem modeWeight_nonneg (s : ℂ) : 0 ≤ modeWeight s :=
  inv_nonneg.mpr (sq_nonneg ‖s‖)

theorem scalarDeficit_eq {s : ℂ} (hs : s ≠ 0) :
    scalarDeficit s = 2 * s.im ^ 2 / ‖s‖ ^ 4 := by
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hre : (s ^ 2).re = ‖s‖ ^ 2 - 2 * s.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, pow_two s, Complex.mul_re]
    ring
  rw [scalarDeficit, modeWeight, Complex.inv_re, Complex.normSq_eq_norm_sq, norm_pow, hre]
  field_simp; ring

theorem scalarDeficit_nonneg {s : ℂ} (hs : s ≠ 0) : 0 ≤ scalarDeficit s := by
  rw [scalarDeficit_eq hs]
  exact div_nonneg (mul_nonneg (zero_le_one.trans one_le_two) (sq_nonneg _))
    (pow_nonneg (norm_nonneg _) _)

#print axioms modeWeight_nonneg
#print axioms scalarDeficit_eq
#print axioms scalarDeficit_nonneg

end HilbertPolya.Spectral
