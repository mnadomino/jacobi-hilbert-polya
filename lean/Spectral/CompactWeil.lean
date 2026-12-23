import Spectral.CompactContour
import Spectral.DiskLogLinear

/-! The compact-test contour with the polynomial bound proved for its actual
finite Xi quotient. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Real Classical
open MeasureTheory Complex Set Filter Topology
open HilbertPolya.Spectral.Arithmetic
open HilbertPolya.Spectral.PrimeBands

namespace HilbertPolya.Spectral.CompactTrace

theorem quotient_polynomial :
    ∀ᶠ R : ℝ in atTop, ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧ (∀ w, xi w = removed R w * g w) ∧
      (∀ w : ℂ, ‖w‖ ≤ 2 * R → g w ≠ 0) ∧
      ∀ a ∈ Icc (-1 : ℝ) 2, ∀ t, |t| = R →
        ‖logDeriv g (vertical a t)‖ ≤ 20 * (1 + R) ^ (2 : ℕ) := by
  obtain ⟨C, hC, outer⟩ := quotient_outer
  filter_upwards [disk_rates C 1 hC zero_lt_one, eventually_ge_atTop (4 : ℝ)] with R hR hr
  obtain ⟨g, hd, hf, hn⟩ := disk_quotient R hr
  let B := C * (2 * R) * Real.log (2 + 2 * R)
  let D := Real.log 2 + massR R * Real.log (5 * R)
  have hBD : 0 ≤ B + D := by
    have hmass : 0 ≤ massR R := by unfold massR; positivity
    have hl₂ : 0 ≤ Real.log (2 + 2 * R) := Real.log_nonneg (by linarith)
    have hl₅ : 0 ≤ Real.log (5 * R) := Real.log_nonneg (by linarith)
    dsimp [B, D]
    positivity
  have hp := disk_log_bound_linear g R B D hr hd hn (outer R hr g hf) (quotient_center hr hf) hBD
  refine ⟨g, hd, hf, fun w hw => hn w (hw.trans (by linarith)), ?_⟩
  intro a ha t ht
  have hw : ‖vertical a t‖ ≤ 2 * R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, ht]
    have habs : |a| ≤ 2 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
    linarith
  refine (hp _ hw).trans ?_
  have hbound := hR.2
  change 5 * (B + Real.log 3 + D) ≤ 1 / 2 * R ^ 2 at hbound
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]

theorem spectral_contour {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∑' z : XiZeros, (XiOrder z : ℂ) * fhat f z) =
      2 * lineIntegral (fun t => Jf f (line t) * logDeriv xi (line t)) :=
  spectral_contour_of_edge_bound hf hc 2 20 (by norm_num) quotient_polynomial

theorem compact_weil {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∑' s : XiZeros, (XiOrder s : ℂ) * fhat f s) =
      fhat f (Complex.I / 2) + fhat f (-Complex.I / 2) +
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f t) -
        (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
          (f (Real.log n) + f (-Real.log n))) :=
  explicit_formula_of_contour hf hc (spectral_contour hf hc)

#print axioms quotient_polynomial
#print axioms spectral_contour
#print axioms compact_weil

end HilbertPolya.Spectral.CompactTrace
