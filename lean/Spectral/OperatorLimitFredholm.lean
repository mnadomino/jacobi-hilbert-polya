import Spectral.OperatorEigenBasis
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Finite spectral compressions on the even arithmetic quotient. The matrix
is defined by Hilbert-space coefficients, and its determinant is then computed. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
noncomputable section

open Filter Module End
open scoped Topology BigOperators InnerProductSpace

namespace HilbertPolya.Spectral.Translation.OperatorLimitFredholm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L[ℂ] H}

abbrev Index (B : H →L[ℂ] H) :=
  Σ b : OperatorEigenBasis.Index B, Fin (finrank ℂ (OperatorEigenBasis.Fiber B b))

private def fiberBasis (hc : IsCompactOperator B) (b : OperatorEigenBasis.Index B) :
    OrthonormalBasis (Fin (finrank ℂ (OperatorEigenBasis.Fiber B b))) ℂ
      (OperatorEigenBasis.Fiber B b) :=
  letI := OperatorEigenBasis.finiteDimensional hc b
  stdOrthonormalBasis ℂ (OperatorEigenBasis.Fiber B b)

/-- Each basis vector of every positive eigenspace has its own index. -/
def mode (hc : IsCompactOperator B) (i : Index B) : H :=
  (fiberBasis hc i.1 i.2 : H)

theorem mode_eigen (hc : IsCompactOperator B) (i : Index B) :
    B (mode hc i) = (i.1.val : ℂ) • mode hc i :=
  mem_eigenspace_iff.mp (fiberBasis hc i.1 i.2).property

theorem mode_orthonormal (hc : IsCompactOperator B) (hs : IsSelfAdjoint B) :
    Orthonormal ℂ (mode hc) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b
  · subst b
    simpa only [Submodule.coe_inner, mode, Sigma.mk.injEq, heq_eq_eq, true_and] using
      (orthonormal_iff_ite.mp (fiberBasis hc a).orthonormal i j)
  · have hab : (a.val : ℂ) ≠ (b.val : ℂ) :=
      fun e => h (Subtype.ext (Complex.ofReal_injective e))
    have horth := hs.isSymmetric.orthogonalFamily_eigenspaces hab
      (fiberBasis hc a i) (fiberBasis hc b j)
    simpa [mode, h] using horth

theorem mode_total (hc : IsCompactOperator B) (hp : OperatorEigenBasis.Positive B)
    (hi : Function.Injective B) :
    (Submodule.span ℂ (Set.range (mode hc))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (Set.range (mode hc))
  have hf (b : OperatorEigenBasis.Index B) (v : OperatorEigenBasis.Fiber B b) :
      (v : H) ∈ S := by
    have hv := congrArg (OperatorEigenBasis.Fiber B b).subtype ((fiberBasis hc b).sum_repr v)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at hv
    rw [← hv]
    exact S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span ⟨⟨b, j⟩, rfl⟩)
  let e := OperatorEigenBasis.equiv hc hp hi
  apply top_unique
  intro x _
  have hx : HasSum (fun b : OperatorEigenBasis.Index B => ((e x) b : H)) x := by
    simpa only [e, LinearIsometryEquiv.symm_apply_apply] using
      OperatorEigenBasis.hasSum_equiv_symm hc hp hi (e x)
  exact S.isClosed_topologicalClosure.mem_of_tendsto hx
    (Eventually.of_forall fun s => S.le_topologicalClosure
      (S.sum_mem fun b _ => hf b ((e x) b)))

/-- The matrix of the orthogonal compression of the pencil to the span of
the selected modes, in their orthonormal coordinates. -/
def compression (hc : IsCompactOperator B) (s : Finset (Index B)) (z : ℂ) :
    Matrix s s ℂ :=
  fun i j => ⟪mode hc i, mode hc j - z ^ 2 • B (mode hc j)⟫_ℂ

def compressionDet (hc : IsCompactOperator B) (s : Finset (Index B)) (z : ℂ) : ℂ := by
  classical
  exact (compression hc s z).det

theorem compressionDet_eq_prod (hc : IsCompactOperator B) (hs : IsSelfAdjoint B)
    (s : Finset (Index B)) (z : ℂ) :
    compressionDet hc s z = ∏ i ∈ s, (1 - z ^ 2 * (i.1.val : ℂ)) := by
  classical
  have hdiag : compression hc s z =
      Matrix.diagonal (fun i : s => 1 - z ^ 2 * (i.val.1.val : ℂ)) := by
    funext i j
    have h := orthonormal_iff_ite.mp (mode_orthonormal hc hs) i.val j.val
    simp only [compression, mode_eigen, inner_sub_right, inner_smul_right, h]
    by_cases hij : i = j
    · subst j
      simp
    · have hv : i.val ≠ j.val := fun e => hij (Subtype.ext e)
      simp [hv, hij]
  rw [compressionDet, hdiag, Matrix.det_diagonal]
  exact Finset.prod_coe_sort (s := s) (f := fun i : Index B => 1 - z ^ 2 * (i.1.val : ℂ))

/-- Defined by the limit of the finite matrix determinants. -/
def compressionLimit (hc : IsCompactOperator B) (z : ℂ) : ℂ :=
  limUnder atTop (fun s : Finset (Index B) => compressionDet hc s z)

theorem tendsto_of_hasProd (hc : IsCompactOperator B) (hs : IsSelfAdjoint B)
    {z d : ℂ} (h : HasProd (fun i : Index B => 1 - z ^ 2 * (i.1.val : ℂ)) d) :
    Tendsto (fun s : Finset (Index B) => compressionDet hc s z) atTop (𝓝 d) :=
  Tendsto.congr (fun s => (compressionDet_eq_prod hc hs s z).symm) h

theorem compressionLimit_eq_of_hasProd (hc : IsCompactOperator B) (hs : IsSelfAdjoint B)
    {z d : ℂ} (h : HasProd (fun i : Index B => 1 - z ^ 2 * (i.1.val : ℂ)) d) :
    compressionLimit hc z = d :=
  (tendsto_of_hasProd hc hs h).limUnder_eq

/-- Summability of the eigenvalues, with dimensions counted, gives local
uniform convergence of the finite compression determinants. -/
theorem tendstoLocallyUniformly_of_summable (hc : IsCompactOperator B) (hs : IsSelfAdjoint B)
    (hu : Summable (fun i : Index B => ‖(i.1.val : ℂ)‖)) :
    TendstoLocallyUniformly (fun s : Finset (Index B) => compressionDet hc s)
      (fun z : ℂ => ∏' i : Index B, (1 - z ^ 2 * (i.1.val : ℂ))) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  have hp : HasProdUniformlyOn
      (fun (i : Index B) (z : ℂ) => 1 + -(z ^ 2 * (i.1.val : ℂ)))
      (fun z : ℂ => ∏' i : Index B, (1 + -(z ^ 2 * (i.1.val : ℂ))))
      (Metric.closedBall 0 r) := by
    refine Summable.hasProdUniformlyOn_one_add (isCompact_closedBall _ _) (hu.mul_left (r ^ 2))
      (Eventually.of_forall fun i z hz => ?_) fun i => ?_
    · have hz' : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz' 2) (norm_nonneg _)
    · exact ((continuous_id.pow 2).mul continuous_const).neg.continuousOn
  have hd := (hp.tendstoUniformlyOn.mono hr).congr
    (F' := fun s : Finset (Index B) => compressionDet hc s)
    (Eventually.of_forall fun s z _ => by
      simpa only [sub_eq_add_neg] using (compressionDet_eq_prod hc hs s z).symm)
  simpa only [sub_eq_add_neg] using hd

#print axioms mode
#print axioms mode_eigen
#print axioms mode_orthonormal
#print axioms mode_total
#print axioms compression
#print axioms compressionDet
#print axioms compressionDet_eq_prod
#print axioms compressionLimit
#print axioms tendsto_of_hasProd
#print axioms compressionLimit_eq_of_hasProd
#print axioms tendstoLocallyUniformly_of_summable

end HilbertPolya.Spectral.Translation.OperatorLimitFredholm
