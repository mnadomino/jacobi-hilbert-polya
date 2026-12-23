import Spectral.GammaCenter
import Spectral.GammaStrip
import Spectral.GammaShift
import Spectral.EvenGrowth
import Spectral.XiSpectrum

/-! Move only the pole-free gamma product. The Gaussian domination
holds throughout the strip, also at small positive variance. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic
open scoped Real

variable {q J : ℕ} {T : ℝ}

theorem gamma_move (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    let f := test q J T (T+δ)
    Integrable (fun t => lineTest f t * gammaLine (line t)) ∧
    lineIntegral (fun t => lineTest f t * gammaLine (line t)) = ∫ t, archTerm f t := by
  intro f
  obtain ⟨C,b,hC,hb,h⟩ := even_strip (J := J) hq hT δ
  obtain ⟨D,hD,k⟩ := gamma_strip
  have hd (z : ℂ) (hz : 1/2 ≤ z.re) (_ : z.re ≤ 2) :
      DifferentiableAt ℂ (gammaProduct f) z :=
    (even_diff (J := J) hq hT δ z).mul (gamma_diff (by linarith))
  let M := C*D*Real.exp (π^2/(2*b))
  have bound (a : ℝ) (ha : a ∈ Set.Icc (1/2:ℝ) 2) (t : ℝ) :
      ‖gammaProduct f (vertical a t)‖ ≤ M * Real.exp (-(b/2)*t^2) := by
    rw [gammaProduct,norm_mul]
    refine (mul_le_mul (h a ha t) (k a ha t) (norm_nonneg _) (by positivity)).trans ?_
    unfold M
    rw [mul_mul_mul_comm,← Real.exp_add,mul_assoc (C*D),← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    field_simp
    nlinarith [sq_nonneg (π-b*|t|),show (b*|t|)^2 = b^2*t^2 by rw [mul_pow,sq_abs]]
  obtain ⟨hi,hj,he⟩ := move_line (gammaProduct f) hd M (b/2) (by unfold M; positivity)
    (half_pos hb) bound
  have eq : (fun t => gammaProduct f (vertical 2 t)) = fun t => lineTest f t * gammaLine (line t) := by
    funext t
    rw [gammaProduct,even_right,vertical,Complex.ofReal_ofNat,line]
  rw [eq] at hi he
  exact ⟨hi,he.trans (central_integral f (converges_test Xi_count hq hT J δ).gamma hj)⟩

#print axioms gamma_move
end HilbertPolya.Spectral.PrimeBands
