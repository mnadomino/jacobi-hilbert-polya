import Spectral.OperatorEigenBasis
import Spectral.OperatorDiagonalDomain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section

open Filter Module
open scoped Topology ENNReal

namespace HilbertPolya.Spectral.Translation.OperatorSignedDomain

open OperatorEigenBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L[ℂ] H}

/-- Orthogonal coordinates on two signed copies of the arithmetic quotient. -/
abbrev Doubled (B : H →L[ℂ] H) :=
  lp (fun i : Bool × Index B => Fiber B i.2) 2

local instance (i : Bool × Index B) : CompleteSpace (Fiber B i.2) :=
  (B.isClosed_eigenspace (i.2.val : ℂ)).completeSpace_coe

/-- The two signed choices of inverse square root on each positive block. -/
def coefficient (i : Bool × Index B) : ℝ :=
  if i.1 then (Real.sqrt i.2.val)⁻¹ else -(Real.sqrt i.2.val)⁻¹

def signed (B : H →L[ℂ] H) : Doubled B →ₗ.[ℂ] Doubled B :=
  OperatorDiagonalDomain.diagonal coefficient

theorem signed_selfAdjoint : (signed B).adjoint = signed B :=
  OperatorDiagonalDomain.selfAdjoint coefficient

omit [CompleteSpace H] in
theorem signed_dense : Dense ((signed B).domain : Set (Doubled B)) :=
  OperatorDiagonalDomain.dense_domain coefficient

omit [CompleteSpace H] in
theorem signed_domain (x : Doubled B) :
    x ∈ (signed B).domain ↔ Summable (fun i => ‖x i‖ ^ 2 / (i.2.val : ℝ)) := by
  rw [← OperatorDiagonalDomain.invSqrt_mem (fun i : Bool × Index B => i.2.val)
    (fun i => i.2.property.1) x]
  change Memℓp _ 2 ↔ Memℓp _ 2
  have he (i : Bool × Index B) : ‖(coefficient i : ℂ) • x i‖ =
      ‖(((Real.sqrt i.2.val)⁻¹ : ℝ) : ℂ) • x i‖ := by
    obtain ⟨sign, r⟩ := i
    cases sign <;> simp [coefficient, norm_smul]
  exact ⟨fun h => h.mono' (fun i => (he i).ge),
    fun h => h.mono' (fun i => (he i).le)⟩

omit [CompleteSpace H] in
theorem signed_range (x : Doubled B) :
    x ∈ (signed B).domain ↔
      ∃ y : Doubled B, ∀ i, x i = (Real.sqrt i.2.val : ℂ) • y i := by
  rw [signed_domain, ← OperatorDiagonalDomain.invSqrt_mem (fun i : Bool × Index B => i.2.val)
    (fun i => i.2.property.1) x]
  exact OperatorDiagonalDomain.invSqrt_range _ (fun i => i.2.property.1) x

open Classical in
omit [CompleteSpace H] in
/-- The finite spectral blocks approximate both the vector and its image. -/
theorem signed_graph_core (x : (signed B).domain) :
    Tendsto
      (fun t : Finset (Bool × Index B) =>
        ((∑ i ∈ t, lp.single 2 i ((x : Doubled B) i)),
          ∑ i ∈ t, lp.single 2 i (signed B x i)))
      atTop (𝓝 ((x : Doubled B), signed B x)) :=
  OperatorDiagonalDomain.graph_core coefficient x

#print axioms signed
#print axioms signed_selfAdjoint
#print axioms signed_dense
#print axioms signed_domain
#print axioms signed_range
#print axioms signed_graph_core

end HilbertPolya.Spectral.Translation.OperatorSignedDomain