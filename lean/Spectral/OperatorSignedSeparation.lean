import Spectral.OperatorSignedSpectrum
import Spectral.OperatorEigenFinite

/-! The signed inverse coefficients have finitely many members in each bounded interval. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorSignedSeparation

open OperatorEigenBasis OperatorSignedDomain OperatorSignedSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L[ℂ] H}

theorem finite_bounded (hc : IsCompactOperator B) {M : ℝ} (hM : 0 < M) :
    {i : Bool × Index B | ‖(coefficient i : ℂ)‖ ≤ M}.Finite := by
  let f : Index B → ℂ := fun i => (i.val : ℂ)
  have hf : Function.Injective f := fun i j h => Subtype.ext (Complex.ofReal_injective h)
  have hs := OperatorEigenFinite.finite_spectrum_norm_ge B hc (inv_pos.mpr (sq_pos_of_pos hM))
  apply ((Set.finite_univ : (Set.univ : Set Bool).Finite).prod (hs.preimage hf.injOn)).subset
  intro i hi
  have hb := i.2.property.1
  refine ⟨Set.mem_univ _, i.2.property.2, ?_⟩
  change ‖(coefficient i : ℂ)‖ ≤ M at hi
  rw [Complex.norm_real, Real.norm_eq_abs] at hi
  have hsq : coefficient i ^ 2 ≤ M ^ 2 := by
    have he := abs_le.mp hi
    nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (by linarith only [he.1] : 0 ≤ M + coefficient i)]
  rw [coefficient_sq] at hsq
  rw [Complex.norm_real, Real.norm_of_nonneg hb.le]
  exact (inv_le_comm₀ (sq_pos_of_pos hM) hb).mpr hsq

theorem reciprocal_bound (hc : IsCompactOperator B) (z : ℂ)
    :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Bool × Index B, ‖((coefficient i : ℂ) - z)⁻¹‖ ≤ K := by
  classical
  let M := ‖z‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let S := (finite_bounded hc hM).toFinset
  have hm (i : Bool × Index B) : i ∈ S ↔ ‖(coefficient i : ℂ)‖ ≤ M :=
    Set.Finite.mem_toFinset _
  let c : Bool × Index B → ℝ := fun i => ‖((coefficient i : ℂ) - z)⁻¹‖
  refine ⟨1 + ∑ i ∈ S, c i, by positivity, ?_⟩
  intro i
  change c i ≤ 1 + ∑ j ∈ S, c j
  by_cases hi : i ∈ S
  · have he := Finset.single_le_sum (f := c) (fun j _ => norm_nonneg _) hi
    linarith
  · have hlarge : M < ‖(coefficient i : ℂ)‖ := lt_of_not_ge (fun h => hi ((hm i).mpr h))
    have hdist : 1 ≤ ‖(coefficient i : ℂ) - z‖ := by
      have he := norm_sub_norm_le (coefficient i : ℂ) z
      dsimp [M] at hlarge
      linarith
    have hc₁ : c i ≤ 1 := by
      dsimp [c]
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hdist
    linarith [Finset.sum_nonneg (s := S) (f := c) (fun j _ => norm_nonneg _)]

#print axioms finite_bounded
#print axioms reciprocal_bound

end HilbertPolya.Spectral.Translation.OperatorSignedSeparation
