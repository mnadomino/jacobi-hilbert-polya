import Spectral.OperatorApproximation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Determinant and compression estimates for approximation numbers. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorVolume

open OperatorApproximation
open Finset InnerProductSpace
open scoped ComplexConjugate Matrix

section Finite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]

private def gram (T : E →L[ℂ] E) : E →ₗ[ℂ] E :=
  T.toLinearMap.adjoint ∘ₗ T.toLinearMap

private theorem gram_symm (T : E →L[ℂ] E) : (gram T).IsSymmetric :=
  T.toLinearMap.isSymmetric_adjoint_comp_self

private def eig (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n) : Fin n → ℝ :=
  (gram_symm T).eigenvalues hn

private def basis (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    OrthonormalBasis (Fin n) ℂ E := (gram_symm T).eigenvectorBasis hn

private theorem gram_inner (T : E →L[ℂ] E) (x : E) :
    inner ℂ x (gram T x) = (↑(‖T x‖^2) : ℂ) := by
  change inner ℂ x (T.toLinearMap.adjoint (T x)) = _
  rw [LinearMap.adjoint_inner_right]
  change inner ℂ (T x) (T x) = _
  rw [inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ _).symm

private theorem eig_nonneg (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (i : Fin n) : 0 ≤ eig T hn i := by
  have e := gram_inner T (basis T hn i)
  have hg : gram T (basis T hn i) = (↑(eig T hn i) : ℂ) • basis T hn i :=
    (gram_symm T).apply_eigenvectorBasis hn i
  rw [hg,inner_smul_right,inner_self_eq_norm_sq_to_K,(basis T hn).orthonormal.norm_eq_one i,
    RCLike.ofReal_one,one_pow,mul_one] at e
  exact (Complex.ofReal_injective e).ge.trans' (sq_nonneg _)

private theorem spectral_norm_sq (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (x : E) :
    ‖T x‖^2 = ∑ i, eig T hn i * ‖(basis T hn).repr x i‖^2 := by
  let b := basis T hn
  have h := gram_inner T x
  rw [← b.sum_inner_mul_inner x (gram T x)] at h
  have e (i : Fin n) : inner ℂ x (b i) * inner ℂ (b i) (gram T x) =
      (↑(eig T hn i * ‖b.repr x i‖^2) : ℂ) := by
    rw [← inner_conj_symm x (b i),← b.repr_apply_apply x i,← b.repr_apply_apply (gram T x) i]
    have hd : b.repr (gram T x) i = (↑(eig T hn i) : ℂ) * b.repr x i :=
      (gram_symm T).eigenvectorBasis_apply_self_apply hn x i
    rw [hd,Complex.ofReal_mul]
    calc
      _ = (↑(eig T hn i) : ℂ) * (conj (b.repr x i) * b.repr x i) := by ring
      _ = _ := by rw [Complex.conj_mul',Complex.ofReal_pow]
  simp_rw [e,← Complex.ofReal_sum] at h
  exact (Complex.ofReal_injective h).symm

private def head {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (p : ℕ) (hp : p ≤ n) : Fin p → E :=
  fun j => b ⟨j,j.isLt.trans_le hp⟩

omit [FiniteDimensional ℂ E] in
private theorem head_orthonormal {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (p : ℕ) (hp : p ≤ n) : Orthonormal ℂ (head b p hp) :=
  b.orthonormal.comp (fun j : Fin p => (⟨j.val,j.isLt.trans_le hp⟩ : Fin n))
    (fun _ _ e => Fin.ext (congrArg (fun j : Fin n => j.val) e))

omit [FiniteDimensional ℂ E] in
private theorem head_repr_zero {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (p : ℕ) (hp : p ≤ n) {x : E} (hx : x ∈ Submodule.span ℂ (Set.range (head b p hp)))
    (j : Fin n) (hj : p ≤ j.val) : b.repr x j = 0 := by
  rw [b.repr_apply_apply]
  refine Submodule.span_induction (p := fun x _ => inner ℂ (b j) x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact b.orthonormal.inner_eq_zero (fun e => by
      have := congrArg Fin.val e
      exact (not_lt_of_ge hj) (this ▸ i.isLt))
  · exact inner_zero_right _
  · intro x y _ _ hx hy
    rw [inner_add_right,hx,hy,add_zero]
  · intro c x _ hx
    rw [inner_smul_right,hx,mul_zero]

/-- The square root of the i-th Gram eigenvalue lower-bounds the
zero-based approximation number. -/
theorem sqrt_eig_le_singular (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (i : Fin n) : Real.sqrt (eig T hn i) ≤ singular T i := by
  by_contra! h
  obtain ⟨H,hH,he⟩ := exists_approx T i (sub_pos.mpr h)
  have he' : ‖T-H‖ < Real.sqrt (eig T hn i) := by linarith only [he]
  let b := basis T hn
  let W := Submodule.span ℂ (Set.range (head b (i.val+1) i.isLt))
  have hW : Module.finrank ℂ W = i.val+1 := by
    simpa using finrank_span_eq_card (head_orthonormal b (i.val+1) i.isLt).linearIndependent
  let L : W →ₗ[ℂ] H.range :=
    (H.toLinearMap.domRestrict W).codRestrict H.range (fun x => ⟨x.val,rfl⟩)
  have hH' : Module.finrank ℂ H.range ≤ i := by
    exact_mod_cast (show (Module.finrank ℂ H.range : Cardinal) ≤ (i.val : Cardinal) by
      rw [Module.finrank_eq_rank]; exact hH)
  have hL : ¬ Function.Injective L := by
    intro hi
    have e := LinearMap.finrank_le_finrank_of_injective hi
    rw [hW] at e
    omega
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hL
  let z := x.val-y.val
  have hz : z ≠ 0 := fun e => hne (Subtype.ext (sub_eq_zero.mp e))
  have hzW : z ∈ W := W.sub_mem x.prop y.prop
  have hzH : H z = 0 := by
    change H (x.val-y.val) = 0
    rw [map_sub,show H x.val = H y.val from congrArg Subtype.val hxy,sub_self]
  have hnorm : eig T hn i * ‖z‖^2 ≤ ‖T z‖^2 := by
    rw [spectral_norm_sq T hn,← b.sum_sq_norm_inner_right z,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← b.repr_apply_apply]
    change eig T hn i * ‖b.repr z j‖^2 ≤ eig T hn j * ‖b.repr z j‖^2
    by_cases hj : j ≤ i
    · exact mul_le_mul_of_nonneg_right ((gram_symm T).eigenvalues_antitone hn hj) (sq_nonneg _)
    · have hj' : i.val+1 ≤ j.val := by
        change ¬ j.val ≤ i.val at hj
        omega
      simp [head_repr_zero b (i.val+1) i.isLt hzW j hj']
  have hlow : Real.sqrt (eig T hn i) * ‖z‖ ≤ ‖T z‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow,Real.sq_sqrt (eig_nonneg T hn i)]
    exact hnorm
  have hup := (T-H).le_opNorm z
  rw [show (T-H) z = T z - H z from rfl,hzH,sub_zero] at hup
  exact (not_lt_of_ge (hlow.trans hup))
    (mul_lt_mul_of_pos_right he' (norm_pos_iff.mpr hz))

private theorem det_gram (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    (gram T).det = (↑(‖T.toLinearMap.det‖^2) : ℂ) := by
  let b := basis T hn
  rw [gram,LinearMap.det_comp]
  have e : T.toLinearMap.adjoint.det = conj (T.toLinearMap.det) := by
    rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix]
    rfl
  rw [e,Complex.conj_mul',Complex.ofReal_pow]

/-- The determinant is the product of square roots of the Gram eigenvalues. -/
theorem det_eq_gram_product (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    ‖T.toLinearMap.det‖ = ∏ i : Fin n, Real.sqrt (eig T hn i) := by
  have e := (gram_symm T).det_eq_prod_eigenvalues hn
  change (gram T).det = ∏ i : Fin n, (↑(eig T hn i) : ℂ) at e
  rw [det_gram T hn,← Complex.ofReal_prod] at e
  have e' := Complex.ofReal_injective e
  have hp := Finset.prod_nonneg (s := (univ : Finset (Fin n))) fun i _ =>
    Real.sqrt_nonneg (eig T hn i)
  apply le_antisymm
  · apply le_of_sq_le_sq _ hp
    rw [← Finset.prod_pow]
    simpa only [Real.sq_sqrt (eig_nonneg T hn _)] using e'.le
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Finset.prod_pow]
    simpa only [Real.sq_sqrt (eig_nonneg T hn _)] using e'.ge

theorem determinant_le (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    ‖T.toLinearMap.det‖ ≤ ∏ i : Fin n, singular T i := by
  rw [det_eq_gram_product T hn]
  exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => sqrt_eig_le_singular T hn i)

private theorem singular_le_sqrt_eig (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (i : Fin n) : singular T i ≤ Real.sqrt (eig T hn i) := by
  let b := basis T hn
  let W := Submodule.span ℂ (Set.range (head b i.val i.isLt.le))
  let _ : CompleteSpace W := FiniteDimensional.complete ℂ W
  let H := T ∘L W.starProjection
  have hW : Module.finrank ℂ W = i := by
    simpa using finrank_span_eq_card (head_orthonormal b i.val i.isLt.le).linearIndependent
  have hH : rank H ≤ (i.val : Cardinal) := by
    change (T.toLinearMap.comp W.starProjection.toLinearMap).rank ≤ _
    apply (LinearMap.rank_comp_le_right _ _).trans
    change Module.rank ℂ W.starProjection.range ≤ _
    rw [W.range_starProjection,← Module.finrank_eq_rank,hW]
  refine (singular_le_error T H hH).trans ?_
  apply (T-H).opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  let q := x - W.starProjection x
  have hqw : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  have hq : ‖q‖ ≤ ‖x‖ := by
    change ‖x - W.starProjection x‖ ≤ _
    rw [← W.starProjection_orthogonal_val]
    exact Wᗮ.norm_starProjection_apply_le x
  have hq' : ‖T q‖ ≤ Real.sqrt (eig T hn i) * ‖q‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [spectral_norm_sq T hn,mul_pow,Real.sq_sqrt (eig_nonneg T hn i),
      ← b.sum_sq_norm_inner_right q,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← b.repr_apply_apply]
    change eig T hn j * ‖b.repr q j‖^2 ≤ eig T hn i * ‖b.repr q j‖^2
    by_cases hj : i ≤ j
    · exact mul_le_mul_of_nonneg_right ((gram_symm T).eigenvalues_antitone hn hj) (sq_nonneg _)
    · have hj' : j.val < i.val := lt_of_not_ge hj
      have hm : b j ∈ W := Submodule.subset_span ⟨⟨j.val,hj'⟩,rfl⟩
      have hz : b.repr q j = 0 := by rw [b.repr_apply_apply]; exact (W.mem_orthogonal q).mp hqw _ hm
      simp [hz]
  have he : (T-H) x = T q := by
    change T x - T (W.starProjection x) = T (x-W.starProjection x)
    rw [map_sub]
  rw [he]
  exact hq'.trans (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))

theorem determinant_eq (T : E →L[ℂ] E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    ‖T.toLinearMap.det‖ = ∏ i : Fin n, singular T i := by
  rw [det_eq_gram_product T hn]
  exact prod_congr rfl (fun i _ => le_antisymm (sqrt_eig_le_singular T hn i) (singular_le_sqrt_eig T hn i))

end Finite

section Compression

variable {E F G K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Composing on either side by contractions cannot increase approximation numbers. -/
theorem singular_contract (T : E →L[ℂ] F) (A : G →L[ℂ] E) (B : F →L[ℂ] K)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (i : ℕ) :
    singular (B ∘L T ∘L A) i ≤ singular T i := by
  by_contra! h
  obtain ⟨H,hH,hh⟩ := exists_approx T i (sub_pos.mpr h)
  have he : ‖T-H‖ < singular (B ∘L T ∘L A) i := by linarith only [hh]
  have hr : rank (B ∘L H ∘L A) ≤ (i : Cardinal) := by
    change (B.toLinearMap.comp (H.toLinearMap.comp A.toLinearMap)).rank ≤ _
    apply Cardinal.lift_le_nat_iff.mp
    refine (LinearMap.lift_rank_comp_le_right _ _).trans (Cardinal.lift_le_nat_iff.mpr ?_)
    exact (LinearMap.rank_comp_le_left _ _).trans hH
  have hs := singular_le_error (B ∘L T ∘L A) (B ∘L H ∘L A) hr
  rw [show B ∘L T ∘L A - B ∘L H ∘L A = B ∘L (T-H) ∘L A by
    apply ContinuousLinearMap.ext
    intro x
    change B (T (A x)) - B (H (A x)) = B (T (A x) - H (A x))
    rw [map_sub]] at hs
  have hcomp : ‖B ∘L (T-H) ∘L A‖ ≤ ‖T-H‖ := by
    calc
      _ ≤ ‖B‖ * ‖(T-H) ∘L A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(T-H) ∘L A‖ := mul_le_of_le_one_left (norm_nonneg _) hB
      _ ≤ ‖T-H‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hA
  exact he.not_ge (hs.trans hcomp)

end Compression

section Frames

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

private def euclidBasis (m : ℕ) := EuclideanSpace.basisFun (Fin m) ℂ

private def synthesisLin {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {m : ℕ} (x : Fin m → U) : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] U :=
  (euclidBasis m).toBasis.constr ℂ x

private theorem synthesisLin_basis {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {m : ℕ} (x : Fin m → U) (i : Fin m) : synthesisLin x (euclidBasis m i) = x i :=
  (euclidBasis m).toBasis.constr_basis ℂ x i

set_option maxHeartbeats 500000 in
private def synthesis {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {m : ℕ} {x : Fin m → U} (hx : Orthonormal ℂ x) : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] U :=
  (synthesisLin x).isometryOfOrthonormal (v := (euclidBasis m).toBasis)
    (euclidBasis m).orthonormal (by
      have he : synthesisLin x ∘ (euclidBasis m).toBasis = x := funext (synthesisLin_basis x)
      rwa [he])

private theorem synthesis_basis {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {m : ℕ} {x : Fin m → U} (hx : Orthonormal ℂ x) (i : Fin m) :
    synthesis hx (euclidBasis m i) = x i := synthesisLin_basis x i

private theorem synthesis_norm_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {m : ℕ} {x : Fin m → U} (hx : Orthonormal ℂ x) : ‖(synthesis hx).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  simp only [LinearIsometry.coe_toContinuousLinearMap,(synthesis hx).norm_map,one_mul,le_rfl]

/-- Coefficient determinant of an operator on two orthonormal tuples. -/
def coefficientDet {m : ℕ} (T : V →L[ℂ] W) (x : Fin m → V) (y : Fin m → W) : ℂ :=
  Matrix.det (Matrix.of fun i j => inner ℂ (y i) (T (x j)))

theorem coefficient_det_le {m : ℕ} (T : V →L[ℂ] W) (x : Fin m → V) (y : Fin m → W)
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ‖coefficientDet T x y‖ ≤ ∏ i : Fin m, singular T i := by
  let X := (synthesis hx).toContinuousLinearMap
  let Y := (synthesis hy).toContinuousLinearMap
  let C := Y.adjoint ∘L T ∘L X
  let b := euclidBasis m
  have hM : C.toLinearMap.toMatrix b.toBasis b.toBasis =
      Matrix.of (fun i j => inner ℂ (y i) (T (x j))) := by
    ext i j
    rw [LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]
    change inner ℂ (b i) (Y.adjoint (T (X (b j)))) = _
    have hi : Y (b i) = y i := synthesis_basis hy i
    have hj : X (b j) = x j := synthesis_basis hx j
    rw [ContinuousLinearMap.adjoint_inner_right,hi,hj]
    rfl
  have hy' : ‖Y.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact synthesis_norm_le hy
  rw [coefficientDet,← hM,LinearMap.det_toMatrix]
  exact (determinant_le C (finrank_euclideanSpace_fin (𝕜 := ℂ))).trans
    (Finset.prod_le_prod₀ (fun _ _ => singular_nonneg _ _) (fun i _ =>
      singular_contract T X Y.adjoint (synthesis_norm_le hx) hy' i))

end Frames

#check determinant_le
#check determinant_eq
#check singular_contract
#check coefficient_det_le
#print axioms determinant_le
#print axioms determinant_eq
#print axioms singular_contract
#print axioms coefficient_det_le

end HilbertPolya.Spectral.Translation.OperatorVolume
