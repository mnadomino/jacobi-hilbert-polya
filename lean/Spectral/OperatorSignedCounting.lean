import Spectral.OperatorSignedRadii

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorSignedCounting

open OperatorEigenBasis OperatorSignedDomain OperatorSignedSpectrum Module

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {B : H →L[ℂ] H}

def HasEigenvalue (B : H →L[ℂ] H) (z : ℂ) : Prop := ∃ x : Eigenspace B z, x ≠ 0

def multiplicity (B : H →L[ℂ] H) (z : ℂ) : ℕ := finrank ℂ (Eigenspace B z)

theorem multiplicity_pair (i : Index B) {r : ℝ} (hr : 0 ≤ r)
    (h : i.val = (r ^ 2)⁻¹) :
    multiplicity B (r : ℂ) = finrank ℂ (Fiber B i) ∧
    multiplicity B (-(r : ℂ)) = finrank ℂ (Fiber B i) := by
  have ht : coefficient (true, i) = r :=
    OperatorSignedRadii.coefficient_eq_radius (true, i) hr h
  have hf : coefficient (false, i) = -r :=
    OperatorSignedRadii.coefficient_eq_radius (false, i) hr h
  unfold multiplicity
  constructor
  · rw [← ht]
    exact eigenspace_finrank (true, i)
  · rw [← Complex.ofReal_neg, ← hf]
    exact eigenspace_finrank (false, i)

#print axioms HasEigenvalue
#print axioms multiplicity_pair

end HilbertPolya.Spectral.Translation.OperatorSignedCounting