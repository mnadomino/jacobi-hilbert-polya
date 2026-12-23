import Spectral.OperatorDiagonalDomain

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.OperatorDiagonalResolventAt

open OperatorDiagonalDomain

variable {ι : Type*} {E : ι → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

/-- A supplied bounded coordinate multiplier is a two-sided inverse at any
complex parameter outside the image of the real diagonal coefficients. -/
theorem resolvent (a : ι → ℝ) (z : ℂ)
    (hz : ∀ i, (a i : ℂ) ≠ z) (R : lp E 2 →L[ℂ] lp E 2)
    (hR : ∀ y i, R y i = (((a i : ℂ) - z)⁻¹) • y i) :
    (∀ y, ∃ x : (diagonal (E := E) a).domain, (x : lp E 2) = R y ∧
      diagonal a x - z • (x : lp E 2) = y) ∧
    (∀ x : (diagonal (E := E) a).domain,
      R (diagonal a x - z • (x : lp E 2)) = (x : lp E 2)) := by
  have hn (i : ι) : (a i : ℂ) - z ≠ 0 := sub_ne_zero.mpr (hz i)
  have hf (y : lp E 2) (i : ι) : ((a i : ℂ) - z) • R y i = y i := by
    rw [hR, smul_smul, mul_inv_cancel₀ (hn i), one_smul]
  constructor
  · intro y
    have hm : R y ∈ (diagonal (E := E) a).domain := by
      change Memℓp (fun i => (a i : ℂ) • R y i) 2
      have he : (fun i => (a i : ℂ) • R y i) = ⇑(y + z • R y) := by
        funext i
        have h := hf y i
        rw [sub_smul] at h
        exact eq_add_of_sub_eq h
      rw [he]
      exact lp.memℓp _
    refine ⟨⟨R y, hm⟩, rfl, ?_⟩
    apply Subtype.ext
    funext i
    change (a i : ℂ) • R y i - z • R y i = y i
    rw [← sub_smul]
    exact hf y i
  · intro x
    apply Subtype.ext
    funext i
    change R (diagonal a x - z • (x : lp E 2)) i = (x : lp E 2) i
    rw [hR]
    change ((a i : ℂ) - z)⁻¹ •
      ((a i : ℂ) • (x : lp E 2) i - z • (x : lp E 2) i) = _
    rw [← sub_smul, smul_smul, inv_mul_cancel₀ (hn i), one_smul]

#print axioms resolvent
end HilbertPolya.Spectral.OperatorDiagonalResolventAt
