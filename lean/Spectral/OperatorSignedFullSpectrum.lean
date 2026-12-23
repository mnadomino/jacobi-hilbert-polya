import Spectral.OperatorSignedSeparation
import Spectral.OperatorDiagonalResolventAt
import Spectral.OperatorCompactDiagonal
import Spectral.OperatorSignedCounting

/-! Full complex spectrum of the signed unbounded operator. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorSignedFullSpectrum

open OperatorEigenBasis OperatorSignedDomain OperatorSignedSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L[ℂ] H}

/-- The shift by `z` has a bounded two-sided inverse on the full space, with
range contained in the original unbounded operator's domain. -/
def HasBoundedInverse (B : H →L[ℂ] H) (z : ℂ) : Prop :=
  ∃ R : Doubled B →L[ℂ] Doubled B,
    (∀ y, ∃ x : (signed B).domain, (x : Doubled B) = R y ∧
      signed B x - z • (x : Doubled B) = y) ∧
    (∀ x : (signed B).domain,
      R (signed B x - z • (x : Doubled B)) = (x : Doubled B))

def fullSpectrum (B : H →L[ℂ] H) : Set ℂ := {z | ¬ HasBoundedInverse B z}

theorem resolvent_of_off_coefficient (hc : IsCompactOperator B) (z : ℂ)
    (hz : ∀ i : Bool × Index B, (coefficient i : ℂ) ≠ z) : HasBoundedInverse B z := by
  obtain ⟨K, hK, hb⟩ := OperatorSignedSeparation.reciprocal_bound hc z
  let c : Bool × Index B → ℂ := fun i => ((coefficient i : ℂ) - z)⁻¹
  let R := OperatorCompactDiagonal.multiplier (SignedSpace B) c K hK hb
  exact ⟨R, OperatorDiagonalResolventAt.resolvent coefficient z hz R
    (OperatorCompactDiagonal.multiplier_apply _ _ _ _ _)⟩

theorem mem_iff (hc : IsCompactOperator B) (z : ℂ) :
    z ∈ fullSpectrum B ↔ OperatorSignedCounting.HasEigenvalue B z := by
  classical
  constructor
  · intro hs
    by_contra he
    have hn : ∀ j : Bool × Index B, (coefficient j : ℂ) ≠ z := by
      intro j hj
      obtain ⟨v, hv, hvne⟩ := (hasEigenvalue hc j.2).exists_hasEigenvector
      let e := OperatorDiagonalSpectrum.singleEquiv (E := SignedSpace B) coefficient j
        (fun _ h => coefficient_injective (Complex.ofReal_injective h))
      apply he
      rw [← hj]
      refine ⟨e.symm ⟨v, hv⟩, fun hv0 => hvne ?_⟩
      exact congrArg Subtype.val (e.symm.injective (hv0.trans e.symm.map_zero.symm))
    exact hs (resolvent_of_off_coefficient hc z hn)
  · rintro ⟨x, hx⟩ ⟨R, _, hl⟩
    have hz : signed B x.val - z • (x.val : Doubled B) = 0 := x.property
    have hzero : (x.val : Doubled B) = 0 := by
      have hh := hl x.val
      rw [hz, map_zero] at hh
      exact hh.symm
    exact hx (Subtype.ext (Subtype.ext hzero))

#print axioms HasBoundedInverse
#print axioms resolvent_of_off_coefficient
#print axioms mem_iff

end HilbertPolya.Spectral.Translation.OperatorSignedFullSpectrum
