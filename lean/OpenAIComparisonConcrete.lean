import OpenAIComparisonIdentification
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem

/-! Instantiate the checked bridge with the pinned upstream intermediate
theorems. The audit driver is OpenAIIdentificationConstants.lean. -/

open scoped ContDiff

namespace HilbertPolya.OpenAIComparison

open OAI.NumberTheory.ExtendedRiemannHypothesis
open Spectral Spectral.Arithmetic Spectral.Translation Spectral.Translation.OperatorEven
open Spectral.Translation.OperatorConditionalIdentification

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

theorem identification_from_upstream_comparison :
    OperatorSignedFullSpectrum.fullSpectrum (H := EvenSpace) canonicalLimit = XiZeros ∧
    (∀ z ∈ XiZeros,
      OperatorSignedCounting.multiplicity (H := EvenSpace) canonicalLimit z = XiOrder z) ∧
    FredholmApproximation.FredholmDet (H := EvenSpace) canonicalLimit (fun z => Xi z / Xi 0) ∧
    (∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      OperatorArithmeticTrace.SpectralTrace (H := EvenSpace) canonicalLimit
        (fun x => CompactTrace.fhat f x) (HilbertPolya.Sonnet.F02.Wf f)) :=
  identification_of_inputs Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound

end HilbertPolya.OpenAIComparison

#print axioms HilbertPolya.OpenAIComparison.identification_from_upstream_comparison
