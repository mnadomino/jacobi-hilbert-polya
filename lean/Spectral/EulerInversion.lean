import Spectral.LinePair
import Spectral.VerticalDecay
import Spectral.VerticalInversion
import Spectral.LineExchange

/-! Evaluate the Euler term on the right line before any contour shift. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory

variable {q J : ℕ} {T : ℝ}

theorem pair_invert (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ x : ℝ) :
    let f := test q J T (T+δ)
    lineIntegral (fun t => lineTest f t * wave x t) = pairInput f x := by
  intro f
  have hi : Integrable (fun t : ℝ =>
      ∫ y : ℝ, pairInput f y * Complex.exp ((t:ℂ)*Complex.I*y)) := by
    unfold f
    simp_rw [pair_transform hq hT]
    exact line_int hq hT δ
  have h := angular_invert (pairInput f) (pair_cont _ _ _ _) (pair_int hq hT _ _) hi x
  unfold f at h
  simp_rw [pair_transform hq hT] at h
  exact h

theorem coefficient (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) (n : ℕ) :
    let f := test q J T (T+δ)
    lineIntegral (fun t => lineTest f t * eulerTerm n t) = (mangoldtTerm f n : ℂ) := by
  intro f
  rw [← euler_cancel,← pair_invert hq hT J δ]
  simp_rw [euler_factor,← mul_assoc (lineTest _ _)]
  rw [lineIntegral,lineIntegral,integral_mul_const,div_mul_eq_mul_div]

theorem euler_integral (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ)
    (hs : Summable (fun n => eulerTerm n 0)) :
    let f := test q J T (T+δ)
    Integrable (fun t => lineTest f t * ∑' n, eulerTerm n t) ∧
    lineIntegral (fun t => lineTest f t * ∑' n, eulerTerm n t) =
      ((∑' n : ℕ, mangoldtTerm f n : ℝ) : ℂ) := by
  intro f
  obtain ⟨hi,ha⟩ := line_exchange (lineTest f) (line_int hq hT δ) hs
  refine ⟨hi, ?_⟩
  have hb := (mangoldt_trace (J := J) hq hT (T+δ)).summable.hasSum
  refine ha.unique ?_
  exact (Complex.ofRealCLM.hasSum hb).congr_fun (fun n => coefficient hq hT J δ n)

#print axioms pair_invert
#print axioms coefficient
#print axioms euler_integral
end HilbertPolya.Spectral.PrimeBands
