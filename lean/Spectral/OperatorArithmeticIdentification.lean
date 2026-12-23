import Spectral.OperatorArithmeticSigned
import Spectral.XiRadiusLabels

/-! Identify the signed eigenvalue support of the arithmetic quotient, carrying
the two-prime estimate as a hypothesis only for the individual Xi parameters. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
noncomputable section

open Filter Module End
open scoped Topology BigOperators

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticIdentification

open OperatorEven OperatorKernelInv PowerRoot
open Arithmetic Arithmetic.RadiusLabels
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

variable {B : EvenSpace →L[ℂ] EvenSpace}
variable (hc : IsCompactOperator B)
variable (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))

include hc hB in
theorem radius_card {r : ℝ} (hr : 0 < r) (hzero : ∃ s ∈ XiZeros, ‖s‖ = r)
    (neg : Bool) :
    OperatorSignedCounting.multiplicity (H := EvenSpace) B (signedRadius r neg) =
      Fintype.card (Label r) := by
  obtain ⟨h₁, h₂, h₃⟩ := transversal r
  obtain ⟨hp, hn⟩ :=
    OperatorArithmeticSigned.multiplicities hc hB hr hzero (reps r) h₁ h₂ h₃
  rw [card_label]
  cases neg
  · exact hp
  · exact hn

private theorem exists_label_iff (z : ℂ) :
    Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z) ↔
      ∃ s ∈ XiZeros, ‖s‖ ≠ 0 ∧ (z = (‖s‖ : ℂ) ∨ z = -(‖s‖ : ℂ)) := by
  constructor
  · rintro ⟨⟨⟨i, b⟩, he⟩⟩
    refine ⟨i.1.val, i.1.property.1, ?_, ?_⟩
    · exact fun h => (Xi_off _ i.1.property.1)
        (by rw [norm_eq_zero.mp h]; simp)
    · cases b
      · exact Or.inl he.symm
      · exact Or.inr he.symm
  · rintro ⟨s, hs, hn, he⟩
    have hr : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg _) hn.symm
    obtain ⟨_, h₂, _⟩ := transversal ‖s‖
    obtain ⟨t, ht, _⟩ := h₂ s hs rfl
    let x : Label ‖s‖ := ⟨⟨t, ht⟩, ⟨0, XiZeros_orders t (mem_reps.mp ht).1⟩⟩
    rcases he with rfl | rfl
    · exact ⟨signedFiber hr false x⟩
    · exact ⟨signedFiber hr true x⟩

include hc hB in
theorem eigenvalue_iff_labels (z : ℂ) :
    OperatorSignedCounting.HasEigenvalue (H := EvenSpace) B z ↔
      Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z) :=
  (OperatorArithmeticSigned.eigenvalue_iff hc hB z).trans (exists_label_iff z).symm

include hc hB in
theorem eigenvalue_iff_Xi {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) (z : ℂ) :
    OperatorSignedCounting.HasEigenvalue (H := EvenSpace) B z ↔ z ∈ XiZeros :=
  (eigenvalue_iff_labels hc hB z).trans (bands.support Xi_data z)

include hc hB in
theorem multiplicity_Xi {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q)
    {z : ℂ} (hz : z ∈ XiZeros) :
    OperatorSignedCounting.multiplicity (H := EvenSpace) B z = XiOrder z := by
  have hv := (bands.support Xi_data z).mpr hz
  obtain ⟨s, hs, hn, he⟩ := (exists_label_iff z).mp hv
  have hr : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg _) hn.symm
  have main (neg : Bool) (h : signedRadius ‖s‖ neg ∈ XiZeros) :
      OperatorSignedCounting.multiplicity (H := EvenSpace) B (signedRadius ‖s‖ neg) =
        XiOrder (signedRadius ‖s‖ neg) :=
    (radius_card hc hB hr ⟨s, hs, rfl⟩ neg).trans (by
      have eqv := (signedFiber hr neg).trans (bands.multiplicity Xi_data _ h)
      simpa only [Fintype.card_fin] using Fintype.card_congr eqv)
  rcases he with rfl | rfl
  · exact main false hz
  · exact main true hz

#print axioms radius_card
#print axioms eigenvalue_iff_labels
#print axioms eigenvalue_iff_Xi
#print axioms multiplicity_Xi

end HilbertPolya.Spectral.Translation.OperatorArithmeticIdentification
