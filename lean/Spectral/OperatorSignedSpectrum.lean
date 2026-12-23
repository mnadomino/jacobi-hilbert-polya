import Spectral.OperatorSignedDomain
import Spectral.OperatorDiagonalBasis
import Spectral.OperatorDiagonalSpectrum

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorSignedSpectrum

open OperatorEigenBasis OperatorSignedDomain Module

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {B : H →L[ℂ] H}

theorem coefficient_sq (j : Bool × Index B) : coefficient j ^ 2 = j.2.val⁻¹ := by
  obtain ⟨s, r⟩ := j
  cases s <;> simp [coefficient, inv_pow, Real.sq_sqrt r.property.1.le]

theorem coefficient_injective : Function.Injective (coefficient (B := B)) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ he
  have hp : i.val = j.val := by
    have hs := congrArg (fun x : ℝ => x ^ 2) he
    rw [coefficient_sq, coefficient_sq] at hs
    exact inv_injective hs
  have hij : i = j := Subtype.ext hp
  subst j
  have hn : 0 < (Real.sqrt i.val)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr i.property.1)
  cases s <;> cases t
  · rfl
  · change -(Real.sqrt i.val)⁻¹ = (Real.sqrt i.val)⁻¹ at he
    linarith
  · change (Real.sqrt i.val)⁻¹ = -(Real.sqrt i.val)⁻¹ at he
    linarith
  · rfl

abbrev SignedSpace (B : H →L[ℂ] H) : Bool × Index B → Type _ := fun i => Fiber B i.2

abbrev Eigenspace (B : H →L[ℂ] H) (z : ℂ) : Submodule ℂ (signed B).domain :=
  OperatorDiagonalSpectrum.eigenspace (E := SignedSpace B) coefficient z

theorem eq_coefficient {z : ℂ} {x : Eigenspace B z} (hx : x ≠ 0) :
    ∃ j : Bool × Index B, (coefficient j : ℂ) = z :=
  (OperatorDiagonalSpectrum.exists_coefficient coefficient z x hx).imp (fun _ h => h.1)

open Classical in
theorem eigenspace_finrank (j : Bool × Index B) :
    finrank ℂ (Eigenspace B (coefficient j : ℂ)) = finrank ℂ (Fiber B j.2) :=
  (OperatorDiagonalSpectrum.singleEquiv (E := SignedSpace B) coefficient j
    (fun _ h => coefficient_injective (Complex.ofReal_injective h))).finrank_eq

variable [CompleteSpace H]

open Classical in
theorem complete_eigenbasis (hc : IsCompactOperator B) :
    ∃ b : HilbertBasis (OperatorDiagonalBasis.Label (SignedSpace B)) ℂ (Doubled B),
      ∀ j, ∃ x : (signed B).domain, (x : Doubled B) = b j ∧
        signed B x = (coefficient j.1 : ℂ) • (x : Doubled B) := by
  let (j : Bool × Index B) : CompleteSpace (Fiber B j.2) :=
    (B.isClosed_eigenspace (j.2.val : ℂ)).completeSpace_coe
  let (j : Bool × Index B) : FiniteDimensional ℂ (Fiber B j.2) :=
    OperatorEigenBasis.finiteDimensional hc j.2
  exact ⟨OperatorDiagonalBasis.basis, OperatorDiagonalBasis.eigenvector_basis coefficient⟩

#print axioms coefficient_sq
#print axioms eq_coefficient
#print axioms eigenspace_finrank
#print axioms complete_eigenbasis

end HilbertPolya.Spectral.Translation.OperatorSignedSpectrum