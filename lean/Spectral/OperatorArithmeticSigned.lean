import Spectral.OperatorArithmeticRadiusLink
import Spectral.OperatorSignedCounting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
noncomputable section

open Filter Module End
open scoped Topology BigOperators

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticSigned

open OperatorEven OperatorKernelInv PowerRoot OperatorEigenBasis
open Arithmetic
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

variable {B : EvenSpace →L[ℂ] EvenSpace}
variable (hc : IsCompactOperator B)
variable (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))

include hc hB in
private theorem positive_spectrum {b : ℝ} (hb : 0 < b) :
    (b : ℂ) ∈ spectrum ℂ B ↔ ∃ s ∈ XiZeros, b = (‖s‖ ^ 2)⁻¹ :=
  OperatorArithmeticRadiusLink.spectrum_iff hc hB hb

include hc hB in
theorem eigenvalue_iff (z : ℂ) :
    OperatorSignedCounting.HasEigenvalue (H := EvenSpace) B z ↔
      ∃ s ∈ XiZeros, ‖s‖ ≠ 0 ∧ (z = (‖s‖ : ℂ) ∨ z = -(‖s‖ : ℂ)) := by
  refine OperatorSignedRadii.eigenvalue_iff (H := EvenSpace) (B := B) ?_ XiZeros ?_ z
  · exact hc
  · intro b hb
    exact positive_spectrum hc hB hb

include hc hB in
theorem multiplicities {r : ℝ} (hr : 0 < r) (hzero : ∃ s ∈ XiZeros, ‖s‖ = r)
    (P : Finset ℂ)
    (h1 : ∀ s ∈ P, s ∈ XiZeros ∧ ‖s‖ = r)
    (h2 : ∀ s ∈ XiZeros, ‖s‖ = r → ∃ t ∈ P, t = s ∨ t = -s)
    (h3 : ∀ s ∈ P, ∀ t ∈ P, t = s ∨ t = -s → t = s) :
    OperatorSignedCounting.multiplicity (H := EvenSpace) B (r : ℂ) = ∑ s ∈ P, XiOrder s ∧
    OperatorSignedCounting.multiplicity (H := EvenSpace) B (-(r : ℂ)) = ∑ s ∈ P, XiOrder s := by
  obtain ⟨s, hs, he⟩ := hzero
  let b : ℝ := (r ^ 2)⁻¹
  have hb : 0 < b := inv_pos.mpr (sq_pos_of_pos hr)
  have hbsp : (b : ℂ) ∈ spectrum ℂ B :=
    (positive_spectrum hc hB hb).2 ⟨s, hs, by rw [he]⟩
  let i : Index (H := EvenSpace) B := ⟨b, hb, hbsp⟩
  have hrank := OperatorArithmeticMultiplicity.eigenspace_finrank hB hr P h1 h2 h3
  obtain ⟨hpos, hneg⟩ := OperatorSignedCounting.multiplicity_pair (H := EvenSpace) i hr.le rfl
  exact ⟨hpos.trans hrank, hneg.trans hrank⟩

#print axioms eigenvalue_iff
#print axioms multiplicities

end HilbertPolya.Spectral.Translation.OperatorArithmeticSigned