import Spectral.OperatorRealSpectrum

/-! Consume spectral reality in the existing trace reindexing of the
canonical limit. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped ContDiff

namespace HilbertPolya.Spectral.Translation.OperatorRealSpectrum

open Arithmetic OperatorEven OperatorKernelInv PowerRoot OperatorConditionalIdentification
open OperatorXiDeterminant OperatorArithmeticTraceLabels OperatorSignedDomain OperatorSignedSpectrum
open OperatorArithmeticTrace CompactTrace

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

private theorem label_value (real : ∀ z ∈ XiZeros, z.im = 0) (j : Labels canonicalLimit) :
    (((labelEquiv canonicalLimit_compact tendsto_canonicalLimit j).1 : XiZeros) : ℂ) =
      (coefficient (H := EvenSpace) (B := canonicalLimit) j.1 : ℂ) := by
  let e := limitIndex canonicalLimit_compact tendsto_canonicalLimit
  let index : LimitIndex canonicalLimit := ⟨j.1.2, j.2⟩
  let i := e.symm index
  have hweight : modeWeight (repPair i) = j.1.2.val := by
    rw [← limitIndex_value canonicalLimit_compact tendsto_canonicalLimit i]
    change (e (e.symm index)).1.val = j.1.2.val
    rw [Equiv.apply_symm_apply]
  have hreal : repPair i = ((repPair i).re : ℂ) := by
    apply Complex.ext (by simp)
    rw [Complex.ofReal_im]
    exact real (repPair i) i.1.property.1
  have hnorm : ‖repPair i‖ = (repPair i).re := by
    calc
      _ = ‖((repPair i).re : ℂ)‖ := congrArg norm hreal
      _ = _ := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (show 0 < (repPair i).re from i.1.property.2)]
  change signedOccurrence (@repPair XiZeros XiOrder) (i, !j.1.1) = _
  rw [OperatorSignedRadii.coefficient_eq_radius (H := EvenSpace) j.1 (norm_nonneg _) hweight.symm,
    hnorm]
  cases h : j.1.1
  · simpa only [signedOccurrence, h, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      Complex.ofReal_neg] using congrArg Neg.neg hreal
  · simpa only [signedOccurrence, h, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      using hreal

theorem trace (real : ∀ z ∈ XiZeros, z.im = 0) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    SpectralTrace (H := EvenSpace) canonicalLimit (fun x => fhat f x) (HilbertPolya.Sonnet.F02.Wf f) := by
  let g := fhat f
  have hs : Summable (fun j : Zeros => ‖g j.1‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa [g, tsum_fintype, norm_mul, Complex.norm_natCast, nsmul_eq_mul] using (spectral_abs hf hc).1
  have repeated : (∑' j : Zeros, g j.1) = ∑' s : XiZeros, (XiOrder s : ℂ) * g s := by
    rw [hs.of_norm.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    simp [tsum_fintype, nsmul_eq_mul]
  let e := labelEquiv canonicalLimit_compact tendsto_canonicalLimit
  have he (j : Labels canonicalLimit) : g ((e j).1 : ℂ) = fourierCoeff f j := by
    rw [show ((e j).1 : ℂ) = (coefficient (H := EvenSpace) (B := canonicalLimit) j.1 : ℂ) from
      label_value real j]
    rfl
  have hs' : Summable (fun j : Labels canonicalLimit => ‖fourierCoeff f j‖) := by
    have h := e.summable_iff.mpr hs
    change Summable (fun j : Labels canonicalLimit => ‖g ((e j).1 : ℂ)‖) at h
    simpa only [he] using h
  have ht' : (∑' j : Labels canonicalLimit, fourierCoeff f j) = HilbertPolya.Sonnet.F02.Wf f := by
    calc
      _ = ∑' j : Zeros, g j.1 := by
        simpa only [Function.comp_def, he] using e.tsum_eq (fun j : Zeros => g j.1)
      _ = _ := repeated.trans (compact_weil hf hc)
  exact realize canonicalLimit_compact hs' ht'

#print axioms trace

end HilbertPolya.Spectral.Translation.OperatorRealSpectrum
