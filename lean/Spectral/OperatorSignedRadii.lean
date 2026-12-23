import Spectral.OperatorSignedSpectrum

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorSignedRadii

open OperatorEigenBasis OperatorSignedDomain OperatorSignedSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L[ℂ] H}

omit [CompleteSpace H] in
theorem coefficient_eq_radius (j : Bool × Index B) {r : ℝ} (hr : 0 ≤ r)
    (h : j.2.val = (r ^ 2)⁻¹) :
    coefficient j = if j.1 then r else -r := by
  simp only [coefficient, h, Real.sqrt_inv, Real.sqrt_sq hr, inv_inv]

theorem eigenvalue_iff (hc : IsCompactOperator B) (S : Set ℂ)
    (hS : ∀ b : ℝ, 0 < b → ((b : ℂ) ∈ spectrum ℂ B ↔
      ∃ s ∈ S, b = (‖s‖ ^ 2)⁻¹)) (z : ℂ) :
    (∃ x : Eigenspace B z, x ≠ 0) ↔
      ∃ s ∈ S, ‖s‖ ≠ 0 ∧ (z = (‖s‖ : ℂ) ∨ z = -(‖s‖ : ℂ)) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨j, hj⟩ := eq_coefficient hx
    obtain ⟨s, hs, he⟩ := (hS j.2.val j.2.property.1).mp j.2.property.2
    have hn : ‖s‖ ≠ 0 := by
      intro zero
      have hpos := j.2.property.1
      rw [he, zero] at hpos
      norm_num at hpos
    refine ⟨s, hs, hn, ?_⟩
    rw [← hj, coefficient_eq_radius j (norm_nonneg s) he]
    cases j.1 <;> simp
  · rintro ⟨s, hs, hn, hz⟩
    let b := (‖s‖ ^ 2)⁻¹
    have hb : 0 < b := inv_pos.mpr (pow_pos (lt_of_le_of_ne (norm_nonneg _) hn.symm) _)
    let r : Index B := ⟨b, hb, (hS b hb).mpr ⟨s, hs, rfl⟩⟩
    let j : Bool × Index B := ⟨z = (‖s‖ : ℂ), r⟩
    have he : (coefficient j : ℂ) = z := by
      rw [coefficient_eq_radius j (norm_nonneg s) rfl]
      rcases hz with hp | hm
      · simp [j, hp]
      · by_cases hp : z = (‖s‖ : ℂ)
        · simp [j, hp]
        · have hf : j.1 = false := decide_eq_false hp
          rw [hf]
          simpa using hm.symm
    obtain ⟨v, hv, hvne⟩ := (hasEigenvalue hc r).exists_hasEigenvector
    rw [← he]
    let e := OperatorDiagonalSpectrum.singleEquiv (E := SignedSpace B) coefficient j
      (fun _ h => coefficient_injective (Complex.ofReal_injective h))
    refine ⟨e.symm ⟨v, hv⟩, fun h => hvne ?_⟩
    have hzero : e.symm (⟨v, hv⟩ : SignedSpace B j) = e.symm 0 :=
      h.trans e.symm.map_zero.symm
    exact congrArg Subtype.val (e.symm.injective hzero)

#print axioms eigenvalue_iff

end HilbertPolya.Spectral.Translation.OperatorSignedRadii