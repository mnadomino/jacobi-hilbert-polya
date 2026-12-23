import Spectral.OperatorRealDeterminant
import Spectral.OperatorRealTrace

/-! End-to-end operator identification conditional on spectral reality.
A proof from an alternative arithmetic comparison can enter here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped ContDiff

namespace HilbertPolya.Spectral.Translation.OperatorRealSpectrum

open Arithmetic OperatorEven OperatorConditionalIdentification

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

theorem identification_of_real (real : ∀ z ∈ XiZeros, z.im = 0) :
    OperatorSignedFullSpectrum.fullSpectrum (H := EvenSpace) canonicalLimit = XiZeros ∧
    (∀ z ∈ XiZeros,
      OperatorSignedCounting.multiplicity (H := EvenSpace) canonicalLimit z = XiOrder z) ∧
    FredholmApproximation.FredholmDet (H := EvenSpace) canonicalLimit (fun z => Xi z / Xi 0) ∧
    (∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      OperatorArithmeticTrace.SpectralTrace (H := EvenSpace) canonicalLimit
        (fun x => CompactTrace.fhat f x) (HilbertPolya.Sonnet.F02.Wf f)) :=
  ⟨spectrum_eq real, fun _ hz => multiplicity real hz, determinant real, fun _ => trace real⟩

#print axioms identification_of_real

end HilbertPolya.Spectral.Translation.OperatorRealSpectrum
