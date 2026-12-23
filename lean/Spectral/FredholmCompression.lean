import Spectral.FredholmTransfer

/-! The trace-approximation determinant on finite invariant compressions. -/
noncomputable section
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.FredholmCompression

open FredholmCarrier FredholmTransfer ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def compress (U : Submodule ℂ H) [U.HasOrthogonalProjection] (A : H →L[ℂ] H) :
    H →L[ℂ] H := U.starProjection ∘L A ∘L U.starProjection

theorem range_le (U : Submodule ℂ H) [U.HasOrthogonalProjection] (A : H →L[ℂ] H) :
    (compress U A).toLinearMap.range ≤ U := by
  rintro _ ⟨x, rfl⟩
  exact (U.orthogonalProjectionOnto (A (U.starProjection x))).property

instance (U : Submodule ℂ H) [U.HasOrthogonalProjection] [FiniteDimensional ℂ U]
    (A : H →L[ℂ] H) : FiniteDimensional ℂ (compress U A).toLinearMap.range :=
  Submodule.finiteDimensional_of_le (range_le U A)

theorem detAt_eq_restrict (U : Submodule ℂ H) [U.HasOrthogonalProjection]
    [FiniteDimensional ℂ U] (A : H →L[ℂ] H)
    (hA : ∀ x ∈ U, A x ∈ U) (z : ℂ) :
    detAt (compress U A) z =
      ((1 : U →ₗ[ℂ] U) - z ^ 2 • A.toLinearMap.restrict hA).det := by
  have hr : ((-z ^ 2) • compress U A).toLinearMap.range ≤ U := by
    rintro _ ⟨x, rfl⟩
    exact U.smul_mem _ (range_le U A (LinearMap.mem_range_self _ x))
  unfold detAt
  rw [finiteDet_eq_carrier _ hr]
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [coe_affine_apply]
  change x.val + (1 : ℂ) • ((-z ^ 2) • U.starProjection (A (U.starProjection x.val))) =
    x.val - z ^ 2 • A x.val
  rw [U.starProjection_mem_subspace_eq_self x,
    U.starProjection_mem_subspace_eq_self ⟨A x.val, hA _ x.property⟩,
    one_smul, neg_smul, sub_eq_add_neg]

#print axioms range_le
#print axioms detAt_eq_restrict

end HilbertPolya.Spectral.Translation.FredholmCompression
