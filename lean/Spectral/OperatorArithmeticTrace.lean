import Spectral.CompactWeil
import Spectral.OperatorArithmeticTraceLabels
import Spectral.OperatorDiagonalTrace
import Spectral.TraceOccurrenceCarry

/-! The compact-test calculus of the actual doubled operator and its trace
in the complete arithmetic eigenbasis. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

open Filter InnerProductSpace
open scoped Topology ContDiff

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticTrace

open OperatorEven OperatorKernelInv PowerRoot OperatorSignedSpectrum OperatorSignedDomain
open OperatorArithmeticTraceLabels Arithmetic CompactTrace

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

private theorem repeated_sum (g : ℂ → ℂ)
    (hs : Summable (fun s : XiZeros => ‖(XiOrder s : ℂ) * g s‖)) :
    Summable (fun j : Zeros => ‖g j.1‖) ∧
    (∑' j : Zeros, g j.1) = ∑' s : XiZeros, (XiOrder s : ℂ) * g s := by
  have hh : Summable (fun j : Zeros => ‖g j.1‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype, norm_mul, Complex.norm_natCast, nsmul_eq_mul] using hs
  refine ⟨hh, ?_⟩
  rw [hh.of_norm.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  simp [tsum_fintype, nsmul_eq_mul]

variable {B : EvenSpace →L[ℂ] EvenSpace}
variable (hcompact : IsCompactOperator B)
variable (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))

def fourierCoeff (f : ℝ → ℂ) (j : Labels B) : ℂ :=
  fhat f (coefficient (H := EvenSpace) (B := B) j.1)

include hcompact hB in
theorem fourier_sum {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Summable (fun j : Labels B => ‖fourierCoeff f j‖) ∧
    (∑' j : Labels B, fourierCoeff f j) = HilbertPolya.Sonnet.F02.Wf f := by
  obtain ⟨hs, ht⟩ := repeated_sum (fhat f) (spectral_abs hf hc).1
  let e := labelEquiv (B := B) hcompact hB
  have he (j : Labels B) : fhat f ((e j).1 : ℂ) = fourierCoeff f j := by
    rw [show ((e j).1 : ℂ) = (coefficient (H := EvenSpace) (B := B) j.1 : ℂ) from label_value hcompact hB bands j]
    rfl
  constructor
  · have hh := (e.summable_iff).2 hs
    change Summable (fun j : Labels B => ‖fhat f ((e j).1 : ℂ)‖) at hh
    simpa only [he] using hh
  · calc
      _ = ∑' j : Zeros, fhat f j.1 := by
        simpa only [Function.comp_def, he] using e.tsum_eq (fun j : Zeros => fhat f j.1)
      _ = _ := ht.trans (compact_weil hf hc)

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H] {C : H →L[ℂ] H}

def TraceRealized (C : H →L[ℂ] H) (a : OperatorDiagonalBasis.Label (SignedSpace C) → ℂ)
    (w : ℂ) : Prop :=
    ∃ (b : HilbertBasis (OperatorDiagonalBasis.Label (SignedSpace C)) ℂ (Doubled C))
      (T : Doubled C →L[ℂ] Doubled C),
      (∀ j, ∃ x : (signed C).domain,
        (x : Doubled C) = b j ∧ signed C x = (coefficient j.1 : ℂ) • (x : Doubled C)) ∧
      (∀ j, T (b j) = a j • b j) ∧
      Summable (OperatorApproximation.singular T) ∧
      HasSum (fun j => inner ℂ (b j) (T (b j))) w

theorem realize (hC : IsCompactOperator C)
    {a : OperatorDiagonalBasis.Label (SignedSpace C) → ℂ} {w : ℂ}
    (hs : Summable (fun j => ‖a j‖)) (ht : (∑' j, a j) = w) : TraceRealized C a w := by
  obtain ⟨b, hb⟩ := complete_eigenbasis hC
  refine ⟨b, OperatorDiagonalTrace.diagonal b a, hb, ?_, ?_, ?_⟩
  · exact OperatorDiagonalTrace.diagonal_eigen b hs
  · exact OperatorDiagonalTrace.trace_class b hs
  · rw [← ht]
    exact OperatorDiagonalTrace.diagonal_trace b hs
end Generic

#print axioms fourier_sum
#print axioms realize

end HilbertPolya.Spectral.Translation.OperatorArithmeticTrace
