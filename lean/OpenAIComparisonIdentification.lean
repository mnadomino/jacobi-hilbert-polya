import OpenAIComparisonNoExcess
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Target
import Spectral.ZetaParameters
import Spectral.OperatorRealIdentification

/-! The operator uses the forward prime-excess comparison through four
explicit theorem inputs. No upstream conclusion about the critical line
is imported as a proof. -/

open scoped ContDiff

namespace HilbertPolya.OpenAIComparison

open Filter OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

theorem critical_line_of_inputs (forward : PrimeTarget) (digits : HasDigitPrimes)
    (upper : ArithmeticBound) (lower : GainLowerBound) : CriticalLine := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨K, _, _, _, density, excess⟩ := forward failure
  obtain ⟨q, large⟩ := digits K 1000000
  obtain ⟨g, params, often⟩ := excess q.q q.prime_q
  exact often (eventually_no_excess upper lower K density q large.le params g)

open Spectral Spectral.Arithmetic Spectral.Translation.OperatorEven
open Spectral.Translation.OperatorConditionalIdentification
open Spectral.Translation

theorem reality_of_inputs (forward : PrimeTarget) (digits : HasDigitPrimes)
    (upper : ArithmeticBound) (lower : GainLowerBound) : ∀ z ∈ XiZeros, z.im = 0 :=
  reality_iff.mpr (critical_line_of_inputs forward digits upper lower).riemannHypothesis

local instance : CompleteSpace EvenSpace :=
  (even_closed Theta.reflect_K).completeSpace_coe

theorem identification_of_inputs (forward : PrimeTarget) (digits : HasDigitPrimes)
    (upper : ArithmeticBound) (lower : GainLowerBound) :
    OperatorSignedFullSpectrum.fullSpectrum (H := EvenSpace) canonicalLimit = XiZeros ∧
    (∀ z ∈ XiZeros,
      OperatorSignedCounting.multiplicity (H := EvenSpace) canonicalLimit z = XiOrder z) ∧
    FredholmApproximation.FredholmDet (H := EvenSpace) canonicalLimit (fun z => Xi z / Xi 0) ∧
    (∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      OperatorArithmeticTrace.SpectralTrace (H := EvenSpace) canonicalLimit
        (fun x => CompactTrace.fhat f x) (HilbertPolya.Sonnet.F02.Wf f)) :=
  OperatorRealSpectrum.identification_of_real (reality_of_inputs forward digits upper lower)

end HilbertPolya.OpenAIComparison

#print axioms HilbertPolya.OpenAIComparison.critical_line_of_inputs
#print axioms HilbertPolya.OpenAIComparison.reality_of_inputs
#print axioms HilbertPolya.OpenAIComparison.identification_of_inputs
