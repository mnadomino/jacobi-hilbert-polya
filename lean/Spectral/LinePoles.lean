import Spectral.PoleLaplace
import Spectral.EulerInversion

/-! Invert each reciprocal on the right line, then reassemble the two
half-lines with no pole on the path of integration. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set Complex

private def piece (f : ℝ → ℝ) (s : ℂ) (x : ℝ) := (f x : ℂ) * exp (x*(I*s))

private theorem laplace_piece (f : ℝ → ℝ) (x : ℝ) :
    pairInput f x * (Real.exp (-2*x) : ℂ) =
      piece f (I/2) x + piece f (-I/2) (-x) ∧
    pairInput f x * (Real.exp (-1*x) : ℂ) =
      piece f (-I/2) x + piece f (I/2) (-x) := by
  have e : I * (I/2) = -(1/2:ℂ) := by rw [← mul_div_assoc,I_mul_I,neg_div]
  have e' : I * (-I/2) = 1/2 := by rw [← mul_div_assoc,mul_neg,I_mul_I,neg_neg]
  constructor <;>
    rw [pairInput,mul_assoc,ofReal_exp,← Complex.exp_add,add_mul,piece,piece,e,e'] <;>
    push_cast <;> ring_nf

variable {q J : ℕ} {T : ℝ}

def rationalPart (f : ℝ → ℝ) (t : ℝ) :=
  lineTest f t * (1/line t + 1/(line t-1))

theorem rational_integral (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    let f := test q J T (T+δ)
    Integrable (rationalPart f) ∧ lineIntegral (rationalPart f) =
      transform f (I/2) + transform f (-I/2) := by
  intro f
  have hi : Integrable (lineTest f) := line_int hq hT δ
  obtain ⟨ha,ea⟩ := laplace_line _ hi 2 (by norm_num)
  obtain ⟨hb,eb⟩ := laplace_line _ hi 1 (by norm_num)
  have he : rationalPart f = fun t => lineTest f t * (1/((2:ℝ) + I*t)) +
      lineTest f t * (1/((1:ℝ) + I*t)) := by
    funext t
    rw [rationalPart,mul_add,line,show (2:ℂ)+I*t-1 = 1+I*t by ring]
    push_cast
    rfl
  rw [he]
  refine ⟨ha.add hb, ?_⟩
  have hi₁ : Integrable (piece f (I/2)) := transform_int hq hT _ _ _
  have hi₂ : Integrable (piece f (-I/2)) := transform_int hq hT _ _ _
  have hp (x : ℝ) : lineIntegral (fun t => lineTest f t * wave x t) = pairInput f x :=
    pair_invert hq hT J δ x
  simp_rw [hp,fun x => (laplace_piece f x).1] at ea
  simp_rw [hp,fun x => (laplace_piece f x).2] at eb
  rw [integral_add hi₁.integrableOn hi₂.comp_neg.integrableOn,integral_comp_neg_Ioi,
    neg_zero] at ea
  rw [integral_add hi₂.integrableOn hi₁.comp_neg.integrableOn,integral_comp_neg_Ioi,
    neg_zero] at eb
  have split (s : ℂ) (hi' : Integrable (piece f s) volume) :
      transform f s = (∫ x in Iic (0:ℝ), piece f s x) + ∫ x in Ioi (0:ℝ), piece f s x :=
    (intervalIntegral.integral_Iic_add_Ioi (b := 0) (μ := volume) (f := piece f s)
      hi'.integrableOn hi'.integrableOn).symm
  unfold lineIntegral at ea eb ⊢
  rw [integral_add ha hb,add_div,ea,eb,split _ hi₁,split _ hi₂]
  abel

#print axioms rational_integral
end HilbertPolya.Spectral.PrimeBands
