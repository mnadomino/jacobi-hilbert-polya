import Spectral.OperatorLimitXiFredholm
import Spectral.OperatorArithmeticTraceAssembly

/-! F04.2. Assemble the three identifications on the unique reference limit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter
open scoped Topology ContDiff

namespace HilbertPolya.Spectral.Translation.OperatorConditionalIdentification

open Arithmetic OperatorEven OperatorKernelInv PowerRoot PrimeBands

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

private theorem exists_limit :
    ∃ B : EvenSpace →L[ℂ] EvenSpace, IsCompactOperator B ∧
      Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B) := by
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  obtain ⟨B, _, hc, hB, _⟩ := OperatorPowerConvergence.norm_limit
    (H := EvenSpace) (U := fun _ : ℕ => A) OperatorArithmetic.compact tendsto_const_nhds
    (Eventually.of_forall fun _ : ℕ => OperatorArithmetic.compact) hsucc
  exact ⟨B, hc, hB⟩

/-- The unique operator norm limit of the reference powers of the arithmetic operator. -/
def canonicalLimit : EvenSpace →L[ℂ] EvenSpace :=
  Classical.choose exists_limit

theorem canonicalLimit_compact : IsCompactOperator canonicalLimit :=
  (Classical.choose_spec exists_limit).1

theorem tendsto_canonicalLimit :
    Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 canonicalLimit) :=
  (Classical.choose_spec exists_limit).2

theorem eq_canonicalLimit {B : EvenSpace →L[ℂ] EvenSpace}
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B)) :
    B = canonicalLimit :=
  tendsto_nhds_unique hB tendsto_canonicalLimit

/-- Theorem 1.2 under (6.1) for two fixed large primes and common unbounded precisions. -/
theorem identification_of_length {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (lp : 1000000 < p) (lq : 1000000 < q) (hn : p ≠ q)
    (lengths : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
      LengthBound J hp lp ∧ LengthBound J hq lq) :
    OperatorSignedFullSpectrum.fullSpectrum (H := EvenSpace) canonicalLimit = XiZeros ∧
    (∀ z ∈ XiZeros,
      OperatorSignedCounting.multiplicity (H := EvenSpace) canonicalLimit z = XiOrder z) ∧
    FredholmApproximation.FredholmDet (H := EvenSpace) canonicalLimit (fun z => Xi z / Xi 0) ∧
    (∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      OperatorArithmeticTrace.SpectralTrace (H := EvenSpace) canonicalLimit
        (fun x => CompactTrace.fhat f x) (HilbertPolya.Sonnet.F02.Wf f)) := by
  have bands := OperatorArithmeticLength.bands_of_length hp hq lp lq hn lengths
  exact ⟨OperatorArithmeticFullSpectrum.spectrum_eq canonicalLimit_compact tendsto_canonicalLimit bands,
    fun _ hz => OperatorArithmeticIdentification.multiplicity_Xi
      canonicalLimit_compact tendsto_canonicalLimit bands hz,
    OperatorLimitXiFredholm.limit_fredholm_xi canonicalLimit_compact tendsto_canonicalLimit bands,
    fun _ hf hc => OperatorArithmeticTrace.compact_calculus_trace
      canonicalLimit_compact tendsto_canonicalLimit bands hf hc⟩

#check canonicalLimit
#check tendsto_canonicalLimit
#check eq_canonicalLimit
#check identification_of_length
#check OperatorArithmeticLength.bands_of_length
#check OperatorArithmeticFullSpectrum.spectrum_eq
#check OperatorArithmeticIdentification.multiplicity_Xi
#check OperatorLimitXiFredholm.limit_fredholm_xi
#check OperatorArithmeticTrace.compact_calculus_trace
#print axioms canonicalLimit_compact
#print axioms tendsto_canonicalLimit
#print axioms eq_canonicalLimit
#print axioms identification_of_length

end HilbertPolya.Spectral.Translation.OperatorConditionalIdentification
