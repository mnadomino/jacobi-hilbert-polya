import Spectral.OperatorVolume
import Spectral.OperatorMinMax
import Spectral.OperatorSingularPower

/-! Approximation numbers under orthogonal zero extension. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorSingularExtend

open ContinuousLinearMap OperatorApproximation OperatorVolume
open OperatorSingularPower OperatorMinMax
open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem norm_subtype_le (U : Submodule ℂ H) : ‖U.subtypeL‖ ≤ 1 :=
  U.subtypeL.opNorm_le_bound zero_le_one fun x => by simp

private theorem norm_projection_le (U : Submodule ℂ H) [CompleteSpace U] :
    ‖U.orthogonalProjectionOnto‖ ≤ 1 :=
  U.orthogonalProjectionOnto.opNorm_le_bound zero_le_one fun x => by
    simpa only [one_mul] using U.norm_orthogonalProjectionOnto_apply_le x

/-- Orthogonal zero extension preserves every approximation number. -/
theorem singular_extend (U : Submodule ℂ H) [CompleteSpace U] (T : U →L[ℂ] U) (i : ℕ) :
    singular (PowerRoot.extend U T) i = singular T i := by
  apply le_antisymm
  · exact singular_contract T U.orthogonalProjectionOnto U.subtypeL
      (norm_projection_le U) (norm_subtype_le U) i
  · have h : PowerRoot.compress U (PowerRoot.extend U T) = T := by
      apply ContinuousLinearMap.ext
      intro x
      change U.orthogonalProjectionOnto
        (T (U.orthogonalProjectionOnto (x : H)) : H) = T x
      simp only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    calc
      singular T i = singular (PowerRoot.compress U (PowerRoot.extend U T)) i := by rw [h]
      _ ≤ singular (PowerRoot.extend U T) i :=
        singular_contract (PowerRoot.extend U T) U.subtypeL U.orthogonalProjectionOnto
          (norm_subtype_le U) (norm_projection_le U) i

variable [CompleteSpace H]

/-- The finite-dimensional identity transported to an orthogonal zero extension. -/
theorem singular_Ck_pow_extend (U : Submodule ℂ H) [CompleteSpace U] [FiniteDimensional ℂ U]
    (T : U →L[ℂ] U) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    singular (PowerRoot.Ck k (PowerRoot.extend U T)) i ^ k =
      singular (PowerRoot.extend U T ^ k) i := by
  rw [PowerRoot.Ck_extend U hk, ← PowerRoot.extend_pow U T hk]
  simp only [singular_extend]
  exact singular_Ck_pow_finite T hk i

/-- A finite-rank operator is the zero extension of its compression to
the span of its range and its adjoint range. -/
theorem exists_finite_compression (S : H →L[ℂ] H) {r : ℕ} (hr : rank S ≤ (r : Cardinal)) :
    ∃ (U : Submodule ℂ H) (_ : FiniteDimensional ℂ U) (A : U →L[ℂ] U),
      S = PowerRoot.extend U A := by
  let R := S.range
  let _ : FiniteDimensional ℂ R :=
    Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0)
  let _ : CompleteSpace R := FiniteDimensional.complete ℂ R
  let D : H →L[ℂ] R := S.codRestrict R (fun x => ⟨x, rfl⟩)
  have hfact : R.subtypeL ∘L D = S := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hAdj : S.adjoint.range ≤ D.adjoint.range := by
    rw [← hfact, adjoint_comp]
    exact LinearMap.range_comp_le_range _ _
  let _ : FiniteDimensional ℂ S.adjoint.range := Submodule.finiteDimensional_of_le hAdj
  let U := R ⊔ S.adjoint.range
  let _ : FiniteDimensional ℂ U := Submodule.finiteDimensional_sup _ _
  let _ : CompleteSpace U := FiniteDimensional.complete ℂ U
  refine ⟨U, inferInstance, PowerRoot.compress U S, ?_⟩
  have hrange : S.range ≤ U := le_sup_left
  have hkernel : Uᗮ ≤ S.ker := by
    have h := Submodule.orthogonal_le (show S.adjoint.range ≤ U from le_sup_right)
    rwa [orthogonal_range, adjoint_adjoint] at h
  apply ContinuousLinearMap.ext
  intro x
  have hp : S (x - U.starProjection x) = 0 :=
    hkernel (U.sub_starProjection_mem_orthogonal x)
  rw [map_sub, sub_eq_zero] at hp
  change S x = (U.orthogonalProjectionOnto (S (U.starProjection x)) : H)
  rw [← hp]
  exact congrArg Subtype.val
    (U.orthogonalProjectionOnto_mem_subspace_eq_self (⟨S x, hrange ⟨x, rfl⟩⟩ : U)).symm

/-- Positive normalized powers have the singular-value power identity
for all finite-rank operators on a Hilbert space. -/
theorem singular_Ck_pow_finite_rank (S : H →L[ℂ] H) {r : ℕ} (hr : rank S ≤ (r : Cardinal))
    {k : ℕ} (hk : 0 < k) (i : ℕ) :
    singular (PowerRoot.Ck k S) i ^ k = singular (S^k) i := by
  obtain ⟨U, hU, A, hA⟩ := exists_finite_compression S hr
  rw [hA]
  exact singular_Ck_pow_extend U A hk i

omit [CompleteSpace H] in
private theorem continuous_singular (i : ℕ) :
    Continuous (fun S : H →L[ℂ] H => singular S i) := by
  have h : LipschitzWith 1 (fun S : H →L[ℂ] H => singular S i) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro S T
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    exact singular_dist_le_norm S T i
  exact h.continuous

/-- Trace-class inputs are operator-norm limits of finite-rank inputs.
The fixed-power identity is closed under this convergence. -/
theorem singular_Ck_pow_trace_class (T : H →L[ℂ] H) (hT : Summable (singular T))
    {k : ℕ} (hk : 0 < k) (i : ℕ) :
    singular (PowerRoot.Ck k T) i ^ k = singular (T^k) i := by
  let F : Set (H →L[ℂ] H) := {S | singular (PowerRoot.Ck k S) i ^ k = singular (S^k) i}
  have hclosed : IsClosed F :=
    isClosed_eq (((continuous_singular i).comp (PowerRoot.Ck_continuous k)).pow k)
      ((continuous_singular i).comp (continuous_id.pow k))
  apply hclosed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨r, S, hr, hs, hε'⟩ := finite_rank_trace_approx T hT hε
  refine ⟨S, singular_Ck_pow_finite_rank S hr hk i, ?_⟩
  rw [dist_eq_norm]
  exact (norm_le_traceSum (T-S) hs).trans_lt hε'

#check singular_extend
#check singular_Ck_pow_extend
#print axioms singular_extend
#print axioms singular_Ck_pow_extend
#check exists_finite_compression
#check singular_Ck_pow_finite_rank
#check singular_Ck_pow_trace_class
#print axioms exists_finite_compression
#print axioms singular_Ck_pow_finite_rank
#print axioms singular_Ck_pow_trace_class

end HilbertPolya.Spectral.Translation.OperatorSingularExtend
