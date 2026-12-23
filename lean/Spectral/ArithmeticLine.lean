import Spectral.LinePoles
import Spectral.LineGamma
import Spectral.LineDerivative

/-! Arithmetic evaluation on Re w = 2. Only the separate spectral
interpretation of this same absolutely convergent integral is left here. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic

def rightIntegrand (f : ℝ → ℝ) (t : ℝ) :=
  lineTest f t * logDeriv xi (line t)

def rightValue (f : ℝ → ℝ) := lineIntegral (rightIntegrand f)

def spectralLine (f : ℝ → ℝ) : Prop :=
  (∑' z, spectralTerm f z) = rightValue f

variable {q J : ℕ} {T : ℝ}

/-- All three arithmetic contributions, with the original signs. -/
theorem arithmetic_line (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    let f := test q J T (T+δ)
    Integrable (rightIntegrand f) ∧
    rightValue f = transform f (Complex.I/2) + transform f (-Complex.I/2) +
      (∫ t : ℝ, archTerm f t) - ((∑' n : ℕ, mangoldtTerm f n : ℝ) : ℂ) := by
  intro f
  obtain ⟨ha,ea⟩ := rational_integral hq hT J δ
  obtain ⟨hb,eb⟩ := gamma_move hq hT J δ
  obtain ⟨hc,ec⟩ := euler_integral hq hT J δ (line_sum 0)
  have he : rightIntegrand f = fun t => (rationalPart f t + lineTest f t * gammaLine (line t)) -
      lineTest f t * ∑' n, eulerTerm n t := by
    funext t
    rw [rightIntegrand,line_log,lineArch,mul_sub,mul_add,rationalPart,gammaLine]
  constructor
  · rw [he]
    exact (ha.add hb).sub hc
  unfold rightValue
  rw [he]
  unfold lineIntegral at ea eb ec ⊢
  unfold f
  have eq := integral_sub (ha.add hb) hc
  simp only [Pi.add_apply] at eq
  rw [eq,integral_add ha hb,sub_div,add_div,ea,eb,ec]

theorem weil_iff_spectral (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    let f := test q J T (T+δ)
    WeilEquality f ↔ spectralLine f := by
  intro f
  rw [WeilEquality,spectralLine]
  unfold f
  rw [(arithmetic_line hq hT J δ).2]

theorem identity_of_line (hq : q.Prime) (J : ℕ)
    (hs : ∀ T : ℝ, 0 < T → ∀ δ : ℝ, spectralLine (test q J T (T+δ))) :
    GaussianIdentity gammaWeight XiZeros XiOrder q J :=
  specialize Xi_count hq J fun T hT δ => (weil_iff_spectral hq hT J δ).mpr (hs T hT δ)

#check arithmetic_line
#print axioms arithmetic_line
#print axioms weil_iff_spectral
#print axioms identity_of_line
end HilbertPolya.Spectral.PrimeBands
