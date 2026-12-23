import Spectral.WeilConvergence
import Spectral.WeightedTest
import Spectral.MangoldtTest
import Spectral.XiStrip

/-! Specialize the ordinary, complex-valued arithmetic trace to the
positive-sign Fourier convention. Only the explicit equality is an input
to the specialization, once the radial order estimate is available. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic

def spectralTerm (f : ℝ → ℝ) (z : XiZeros) :=
  (XiOrder z : ℂ) * transform f z

def archTerm (f : ℝ → ℝ) (t : ℝ) :=
  (gammaWeight t : ℂ) * transform f t

/-- The absolute convergence requirements on the three infinite expressions.
The transform also has to be an actual integral throughout the closed strip. -/
structure Converges (f : ℝ → ℝ) : Prop where
  fourier : ∀ s : ℂ, |s.im| ≤ 1/2 →
    Integrable (fun x : ℝ => (f x : ℂ) * Complex.exp (x * (Complex.I*s)))
  spectral : Summable (spectralTerm f)
  gamma : Integrable (archTerm f)
  arithmetic : Summable (mangoldtTerm f)

/-- Equality in the arithmetic part of the trace formula, before taking
real parts. The operator trace is a separate obligation. -/
def WeilEquality (f : ℝ → ℝ) : Prop :=
  (∑' z, spectralTerm f z) =
    transform f (Complex.I/2) + transform f (-Complex.I/2) +
    (∫ t : ℝ, archTerm f t) - ((∑' n : ℕ, mangoldtTerm f n : ℝ) : ℂ)

/-- Only the implication on convergent inputs is needed. -/
def WeilFormula : Prop := ∀ f : ℝ → ℝ, admissible f → Converges f → WeilEquality f

variable {q J : ℕ} {T : ℝ}

theorem spectral_test (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    spectralTerm (test q J T (T+δ)) =
      fun z : XiZeros => gaussianTerm XiOrder (bandVariance J) (Real.log q) T δ z := by
  funext z
  rw [spectralTerm,transform_test hq hT]
  simp only [gaussianTerm,Nat.cast_one,one_mul,mul_assoc]

theorem arch_test (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    archTerm (test q J T (T+δ)) = fun t : ℝ =>
      (gammaWeight t : ℂ) * gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ t := by
  funext t
  rw [archTerm,transform_test hq hT]

theorem converges_test (count : RadialOrderBound XiZeros XiOrder)
    (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    Converges (test q J T (T+δ)) := by
  refine ⟨fun s _ => transform_int hq hT J _ s, ?_, ?_, (mangoldt_trace hq hT _).summable⟩
  · rw [spectral_test hq hT]
    exact spectral_summable Xi_strip count hq hT J δ
  · rw [arch_test hq hT]
    exact gamma_integral hq hT J δ

theorem specialize (count : RadialOrderBound XiZeros XiOrder)
    (hq : q.Prime) (J : ℕ)
    (hw : ∀ T : ℝ, 0 < T → ∀ δ : ℝ, WeilEquality (test q J T (T+δ))) :
    GaussianIdentity gammaWeight XiZeros XiOrder q J := by
  intro T hT δ
  have hi := gamma_integral hq hT J δ
  have hs := spectral_summable Xi_strip count hq hT J δ
  have e := hw T hT δ
  rw [WeilEquality,spectral_test hq hT,transform_test hq hT,transform_test hq hT,
    arch_test hq hT,(mangoldt_trace hq hT _).tsum_eq] at e
  have h := congrArg Complex.re e
  rw [Complex.sub_re,Complex.add_re,Complex.add_re,Complex.ofReal_re] at h
  have er := integral_re hi
  have re (c : ℂ) : RCLike.re c = c.re := rfl
  simp only [re,Complex.re_ofReal_mul] at er
  exact ⟨hs,by simpa only [re,Complex.re_ofReal_mul] using hi.re,
    by rw [h,← er]⟩

theorem gaussian_of_weil (count : RadialOrderBound XiZeros XiOrder) (hw : WeilFormula)
    (hq : q.Prime) (J : ℕ) : GaussianIdentity gammaWeight XiZeros XiOrder q J :=
  specialize count hq J fun _ hT δ =>
    hw _ (test_admissible hq hT _) (converges_test count hq hT J δ)

#check WeilEquality
#check gaussian_of_weil
#print axioms converges_test
#print axioms specialize
#print axioms gaussian_of_weil
end HilbertPolya.Spectral.PrimeBands
