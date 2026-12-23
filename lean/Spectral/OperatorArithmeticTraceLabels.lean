import Spectral.OperatorXiDeterminant
import Spectral.OperatorSignedRadii
import Spectral.TraceOccurrenceCarry

/-! Reindex the complete signed operator basis through the actual positive
limit eigenspaces and the repeated Xi pair labels. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Module
open scoped Topology

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticTraceLabels

open OperatorEven OperatorKernelInv PowerRoot OperatorEigenBasis OperatorSignedSpectrum
open OperatorSignedDomain Arithmetic OperatorXiDeterminant
open HilbertPolya.Sonnet.F02

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

variable {B : EvenSpace →L[ℂ] EvenSpace}

abbrev Labels (B : EvenSpace →L[ℂ] EvenSpace) :=
  OperatorDiagonalBasis.Label (SignedSpace (H := EvenSpace) B)
abbrev Zeros := Σ s : XiZeros, Fin (XiOrder s)

private def splitLabel : Labels B ≃ LimitIndex B × Bool where
  toFun j := (⟨j.1.2, j.2⟩, !j.1.1)
  invFun j := ⟨(!j.2, j.1.1), j.1.2⟩
  left_inv := by rintro ⟨⟨b, i⟩, k⟩; simp
  right_inv := by rintro ⟨⟨i, k⟩, b⟩; simp

private def occurrenceToZero : (Occurrence × Bool) ≃ Zeros :=
  (Equiv.sigmaFiberEquiv (occ Xi_data)).symm.trans
    (Equiv.sigmaCongrRight (fiberEquiv Xi_data))

variable (hc : IsCompactOperator B)
variable (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))

private def pairEquiv : Labels B ≃ Occurrence × Bool :=
  splitLabel.trans ((limitIndex hc hB).symm.prodCongr (Equiv.refl Bool))

def labelEquiv : Labels B ≃ Zeros :=
  (pairEquiv hc hB).trans occurrenceToZero

variable {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q)

include hc hB bands in
theorem label_value (j : Labels B) :
    (((labelEquiv hc hB j).1 : XiZeros) : ℂ) = (coefficient (H := EvenSpace) (B := B) j.1 : ℂ) := by
  let l := (pairEquiv hc hB) j
  have hl : l.2 = !j.1.1 := rfl
  have he : (limitIndex hc hB l.1).1.val = j.1.2.val := by
    change (limitIndex hc hB ((limitIndex hc hB).symm (splitLabel j).1)).1.val = j.1.2.val
    rw [Equiv.apply_symm_apply]
    rfl
  rw [limitIndex_value] at he
  have hp := l.1.1.property.2
  have him := bands.real Xi_data (repPair l.1) l.1.1.property.1
  have hreal : repPair l.1 = ((repPair l.1).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hnorm : ‖repPair l.1‖ = (repPair l.1).re := by
    calc
      _ = ‖((repPair l.1).re : ℂ)‖ := congrArg norm hreal
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < (repPair l.1).re from hp)]
  change signedOccurrence (@repPair XiZeros XiOrder) l = _
  rw [OperatorSignedRadii.coefficient_eq_radius (H := EvenSpace) j.1 (norm_nonneg _) he.symm, hnorm]
  simp only [signedOccurrence, hl]
  cases h : j.1.1
  · simpa only [h, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, Complex.ofReal_neg]
      using congrArg Neg.neg hreal
  · simpa only [h, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] using hreal

#print axioms labelEquiv
#print axioms label_value

end HilbertPolya.Spectral.Translation.OperatorArithmeticTraceLabels
