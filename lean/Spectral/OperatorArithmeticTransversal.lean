import Spectral.OperatorArithmetic
import Spectral.OperatorBandCount

/-! Finite transversals of Xi-zero pairs from the arithmetic spectral circles. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Module End
open scoped Topology BigOperators

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticTransversal

open OperatorEven OperatorKernelInv OperatorInvert Arithmetic PowerRoot OperatorBandCount

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

private theorem value_norm (s : ℂ) : ‖inverseValue s‖ = (‖s‖ ^ 2)⁻¹ := by
  simp [inverseValue, sq]

private theorem value_neg (s : ℂ) : inverseValue (-s) = inverseValue s := by
  simp [inverseValue]

private theorem value_pair {s t : ℂ} (h : inverseValue s = inverseValue t) :
    t = s ∨ t = -s := by
  have h' : (t⁻¹ - s⁻¹) * (t⁻¹ + s⁻¹) = 0 := by
    have he : t⁻¹ * t⁻¹ = s⁻¹ * s⁻¹ := h.symm
    linear_combination he
  rcases mul_eq_zero.mp h' with h₁ | h₂
  · exact Or.inl (inv_injective (sub_eq_zero.mp h₁))
  · right
    apply inv_injective
    rw [inv_neg]
    exact eq_neg_of_add_eq_zero_left h₂

private theorem zero_of_circle {b : ℝ} (hb : 0 < b) {μ : ℂ}
    (hμ : μ ∈ onRadius (H := EvenSpace) A b) :
    ∃ s ∈ XiZeros, inverseValue s = μ ∧ (‖s‖ ^ 2)⁻¹ = b := by
  have hn : μ ≠ 0 := norm_pos_iff.mp (hμ.2.symm ▸ hb)
  obtain ⟨s, hs, he⟩ := (OperatorArithmetic.spectrum_iff hn).mp hμ.1
  exact ⟨s, hs, he, (value_norm s).symm.trans ((congrArg norm he).trans hμ.2)⟩

private theorem value_mem_circle {s : ℂ} (hs : s ∈ XiZeros) {b : ℝ} (hb : 0 < b)
    (he : (‖s‖ ^ 2)⁻¹ = b) : inverseValue s ∈ onRadius (H := EvenSpace) A b := by
  have hnorm := (value_norm s).trans he
  have hn : inverseValue s ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hb)
  exact ⟨(OperatorArithmetic.spectrum_iff hn).mpr ⟨s, hs, rfl⟩, hnorm⟩

/-- A finite set containing exactly one member of each opposite pair at radius `r`. -/
theorem exists_transversal (r : ℝ) :
    ∃ P : Finset ℂ,
      (∀ s ∈ P, s ∈ XiZeros ∧ ‖s‖ = r) ∧
      (∀ s ∈ XiZeros, ‖s‖ = r → ∃ t ∈ P, t = s ∨ t = -s) ∧
      (∀ s ∈ P, ∀ t ∈ P, t = s ∨ t = -s → t = s) := by
  classical
  by_cases hr : 0 < r
  · let b : ℝ := (r ^ 2)⁻¹
    have hb : 0 < b := by dsimp [b]; positivity
    let F := (onRadius_finite (H := EvenSpace) OperatorArithmetic.compact hb).toFinset
    have hF (μ : ℂ) : μ ∈ F ↔ μ ∈ onRadius (H := EvenSpace) A b := Set.Finite.mem_toFinset _
    have hp (μ : F) : ∃ s ∈ XiZeros, ‖s‖ = r ∧ inverseValue s = μ.val := by
      obtain ⟨s, hs, he, hn⟩ := zero_of_circle hb ((hF μ).mp μ.property)
      have hsq : ‖s‖ ^ 2 = r ^ 2 := inv_injective hn
      exact ⟨s, hs, by nlinarith [norm_nonneg s], he⟩
    choose pick hz hnorm hvalue using hp
    refine ⟨F.attach.image pick, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨hz μ, hnorm μ⟩
    · intro s hs hsr
      have hm : inverseValue s ∈ F := (hF _).mpr (value_mem_circle hs hb (by rw [hsr]))
      let μ : F := ⟨inverseValue s, hm⟩
      refine ⟨pick μ, Finset.mem_image.mpr ⟨μ, Finset.mem_attach _ _, rfl⟩, ?_⟩
      exact value_pair (hvalue μ).symm
    · intro s hs t ht hst
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp ht
      have he : inverseValue (pick ν) = inverseValue (pick μ) := by
        rcases hst with h | h
        · rw [h]
        · rw [h, value_neg]
      exact congrArg pick (Subtype.ext ((hvalue ν).symm.trans (he.trans (hvalue μ))))
  · by_cases hz : r = 0 ∧ (0 : ℂ) ∈ XiZeros
    · obtain ⟨rfl, hz⟩ := hz
      refine ⟨{0}, ?_, ?_, ?_⟩
      · intro s hs
        rw [Finset.mem_singleton.mp hs]
        exact ⟨hz, norm_zero⟩
      · intro s _ h
        exact ⟨0, Finset.mem_singleton_self _, Or.inl (norm_eq_zero.mp h).symm⟩
      · simp
    · refine ⟨∅, by simp, ?_, by simp⟩
      intro s hs h
      have h0 : r = 0 := le_antisymm (le_of_not_gt hr) (h ▸ norm_nonneg s)
      have hs0 : s = 0 := norm_eq_zero.mp (h.trans h0)
      exact (hz ⟨h0, hs0 ▸ hs⟩).elim

#print axioms exists_transversal

end HilbertPolya.Spectral.Translation.OperatorArithmeticTransversal
