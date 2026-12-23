import Spectral.BandReality
import Spectral.OperatorConditionalIdentification

/-! An arithmetic proof of reality can feed the checked operator through its
signed labels. The limit operator and multiplicity definitions are unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorRealSpectrum

open Arithmetic OperatorEven OperatorKernelInv PowerRoot
open OperatorArithmeticIdentification OperatorConditionalIdentification
open Arithmetic.RadiusLabels

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

theorem spectrum_eq (real : ∀ z ∈ XiZeros, z.im = 0) :
    OperatorSignedFullSpectrum.fullSpectrum (H := EvenSpace) canonicalLimit = XiZeros := by
  ext z
  exact (OperatorSignedFullSpectrum.mem_iff (H := EvenSpace) canonicalLimit_compact z).trans
    ((eigenvalue_iff_labels canonicalLimit_compact tendsto_canonicalLimit z).trans
      (Xi_data.support_of_real real z))

theorem multiplicity (real : ∀ z ∈ XiZeros, z.im = 0) {z : ℂ} (hz : z ∈ XiZeros) :
    OperatorSignedCounting.multiplicity (H := EvenSpace) canonicalLimit z = XiOrder z := by
  have hr_real : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using real z hz)
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr fun h => Xi_off z hz (by simp [h])
  have hnorm : ‖z‖ = |z.re| :=
    (congrArg norm hr_real).trans ((Complex.norm_real z.re).trans (Real.norm_eq_abs z.re))
  have label_count (sign : Bool) (h : signedRadius ‖z‖ sign ∈ XiZeros) :
      OperatorSignedCounting.multiplicity (H := EvenSpace) canonicalLimit (signedRadius ‖z‖ sign) =
        XiOrder (signedRadius ‖z‖ sign) := by
    refine (radius_card canonicalLimit_compact tendsto_canonicalLimit hr ⟨z, hz, rfl⟩ sign).trans ?_
    have e := (signedFiber hr sign).trans (Xi_data.multiplicity_of_real real _ h)
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  by_cases hneg : z.re < 0
  · have hz' : signedRadius ‖z‖ true = z := by
      change -(‖z‖ : ℂ) = z
      rw [hnorm, abs_of_neg hneg, Complex.ofReal_neg, neg_neg]
      exact hr_real.symm
    simpa only [hz'] using label_count true (by simpa only [hz'] using hz)
  · have hz' : signedRadius ‖z‖ false = z := by
      change (‖z‖ : ℂ) = z
      rw [hnorm, abs_of_nonneg (le_of_not_gt hneg)]
      exact hr_real.symm
    simpa only [hz'] using label_count false (by simpa only [hz'] using hz)

#print axioms spectrum_eq
#print axioms multiplicity

end HilbertPolya.Spectral.Translation.OperatorRealSpectrum
