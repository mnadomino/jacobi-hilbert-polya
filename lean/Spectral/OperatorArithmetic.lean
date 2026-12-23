import Spectral.OperatorEven
import Spectral.OperatorKernelInv

/-! Trace-class expansion and root totality on the actual arithmetic convolution. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HilbertPolya.Spectral.Translation.OperatorArithmetic
open Arithmetic OperatorKernelInv OperatorInvert OperatorEven OperatorConjugate InnerProductSpace
open scoped ComplexConjugate

theorem identify : A = evenOperator := A_eq

theorem nuclear :
    ∃ u v : ℕ → EvenSpace, Summable (fun n => ‖u n‖ * ‖v n‖) ∧
      HasSum (fun n => rankOne ℂ (u n) (v n)) A := by
  let e := Blaschke.quotientBasis Enumerate.nodes Enumerate.nodes_spec
  refine ⟨fun n => evenProjection (inverseG (e n)),
    fun n => evenProjection (inverseG.adjoint (e n)), ?_, ?_⟩
  · exact evenRankTerm_summable_norm.congr (fun n =>
      norm_rankOne (evenProjection (inverseG (e n))) (evenProjection (inverseG.adjoint (e n))))
  · rw [identify]
    exact evenRankTerm_hasSum

theorem compact : IsCompactOperator A := identify.symm ▸ even_compact

theorem spectrum_iff {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ A ↔ ∃ s ∈ XiZeros, inverseValue s = μ := by
  rw [identify]
  exact even_nonzero_spectrum hμ

def offset (B : EvenSpace →L[ℂ] EvenSpace) (μ : ℂ) : Module.End ℂ EvenSpace :=
  B.toLinearMap - μ • LinearMap.id

theorem block {s : ℂ} (hs : s ∈ XiZeros) :
    (∀ x : EvenSpace, (∃ n : ℕ, (offset A (inverseValue s) ^ n) x = 0) ↔
      x.val ∈ pairedEven s) ∧
    Module.finrank ℂ (pairedEven s) = XiOrder s ∧
    (∀ n : ℕ, (∀ x : EvenSpace, x.val ∈ pairedEven s →
      (offset A (inverseValue s) ^ n) x = 0) ↔ XiOrder s ≤ n) := by
  rw [identify]
  exact ⟨even_generalized_iff hs, pairedEven_order hs, even_chain_length hs⟩

theorem primal :
    (Submodule.span ℂ {x : EvenSpace | ∃ s ∈ XiZeros,
      inverseValue s ≠ 0 ∧ ∃ n : ℕ, (offset A (inverseValue s) ^ n) x = 0}
      ).topologicalClosure = ⊤ := by
  rw [identify]
  exact even_primal_root_total

theorem dual :
    (Submodule.span ℂ {x : EvenSpace | ∃ s ∈ XiZeros,
      conj (inverseValue s) ≠ 0 ∧ ∃ n : ℕ,
        (offset (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EvenSpace) (F := EvenSpace) A) (conj (inverseValue s)) ^ n) x = 0}
      ).topologicalClosure = ⊤ := by
  rw [identify]
  exact even_adjoint_root_total

#check identify
#print axioms identify
#check nuclear
#print axioms nuclear
#check compact
#print axioms compact
#check spectrum_iff
#print axioms spectrum_iff
#check block
#print axioms block
#check primal
#print axioms primal
#check dual
#print axioms dual
end HilbertPolya.Spectral.Translation.OperatorArithmetic
