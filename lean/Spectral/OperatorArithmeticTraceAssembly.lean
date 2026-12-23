import Spectral.OperatorArithmeticTrace
import Spectral.OperatorArithmeticLength

set_option autoImplicit false
set_option maxHeartbeats 125000
noncomputable section

open Filter
open scoped Topology ContDiff

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticTrace

open OperatorEven OperatorKernelInv PowerRoot Arithmetic OperatorSignedDomain OperatorSignedSpectrum
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

def SpectralTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (g : ℝ → ℂ) (w : ℂ) : Prop :=
  TraceRealized T (fun j => g (coefficient j.1)) w

private theorem realize_spectral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hc : IsCompactOperator T) (g : ℝ → ℂ) (w : ℂ)
    (a : OperatorDiagonalBasis.Label (SignedSpace T) → ℂ)
    (hs : Summable (fun j => ‖a j‖)) (ht : (∑' j, a j) = w)
    (he : ∀ j, a j = g (coefficient j.1)) : SpectralTrace T g w := by
  have h : a = fun j => g (coefficient j.1) := funext he
  unfold SpectralTrace
  rw [← h]
  exact realize (a := a) hc hs ht

-- Keep the spectrum predicate folded during comparison of concrete labels.
attribute [local irreducible] spectrum

private theorem realize_even {B : EvenSpace →L[ℂ] EvenSpace}
    (hcompact : IsCompactOperator B)
    (f : ℝ → ℂ)
    (h : Summable (fun j : OperatorArithmeticTraceLabels.Labels B => ‖fourierCoeff f j‖) ∧
      (∑' j : OperatorArithmeticTraceLabels.Labels B, fourierCoeff f j) = HilbertPolya.Sonnet.F02.Wf f) :
    SpectralTrace (H := EvenSpace) B (fun x => CompactTrace.fhat f x) (HilbertPolya.Sonnet.F02.Wf f) := by
  exact @realize_spectral EvenSpace _ _ _ B hcompact (fun x => CompactTrace.fhat f x)
    (HilbertPolya.Sonnet.F02.Wf f) (fun (j : OperatorArithmeticTraceLabels.Labels B) => fourierCoeff f j) h.1 h.2 (fun _ => rfl)
theorem compact_calculus_trace {B : EvenSpace →L[ℂ] EvenSpace}
    (hcompact : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    SpectralTrace (H := EvenSpace) B (fun x => CompactTrace.fhat f x) (HilbertPolya.Sonnet.F02.Wf f) := by
  exact realize_even hcompact f (fourier_sum hcompact hB bands hf hc)
theorem compact_calculus_trace_of_supply {B : EvenSpace →L[ℂ] EvenSpace}
    (hcompact : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))
    (supply : PrimeBands.ArithmeticSupply)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    SpectralTrace (H := EvenSpace) B (fun x => CompactTrace.fhat f x) (HilbertPolya.Sonnet.F02.Wf f) := by
  obtain ⟨p, q, hp, hq, lp, lq, hn, lengths⟩ := supply.lengths
  exact compact_calculus_trace hcompact hB
    (OperatorArithmeticLength.bands_of_length hp hq lp lq hn lengths) hf hc

#print axioms compact_calculus_trace
#print axioms compact_calculus_trace_of_supply

end HilbertPolya.Spectral.Translation.OperatorArithmeticTrace
