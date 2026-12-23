import Spectral.OperatorVolume

/-! Multiplicativity bounds for maximal coefficient determinants. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorVolumePower

open OperatorApproximation OperatorVolume
open Finset InnerProductSpace
open scoped Matrix

variable {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Factor the coefficient determinant of a composite through a frame of
the image span, with a zero determinant in the dependent case. -/
theorem coefficient_comp_factor (S : V →L[ℂ] W) (T : U →L[ℂ] V) {m : ℕ}
    (x : Fin m → U) (y : Fin m → W) :
    coefficientDet (S ∘L T) x y = 0 ∨
      ∃ z : Fin m → V, Orthonormal ℂ z ∧
        coefficientDet (S ∘L T) x y = coefficientDet S z y * coefficientDet T x z := by
  let f : Fin m → V := fun j => T (x j)
  by_cases hf : LinearIndependent ℂ f
  · right
    let L := Submodule.span ℂ (Set.range f)
    let _ : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
    have hd : Module.finrank ℂ L = m := by
      simpa using finrank_span_eq_card hf
    let b := (stdOrthonormalBasis ℂ L).reindex (finCongr hd)
    let z : Fin m → V := fun i => (b i).val
    refine ⟨z,b.orthonormal.comp_linearIsometry L.subtypeₗᵢ,?_⟩
    have hx (j : Fin m) : (∑ i, inner ℂ (z i) (T (x j)) • z i) = T (x j) := by
      let q : L := ⟨f j,Submodule.subset_span ⟨j,rfl⟩⟩
      have e := congrArg L.subtype (b.sum_repr' q)
      change (∑ i, inner ℂ (b i) q • (b i).val) = q.val
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using e
    have hM : Matrix.of (fun i j => inner ℂ (y i) ((S ∘L T) (x j))) =
        Matrix.of (fun i j => inner ℂ (y i) (S (z j))) *
          Matrix.of (fun i j => inner ℂ (z i) (T (x j))) := by
      ext i j
      change inner ℂ (y i) (S (T (x j))) = _
      nth_rw 1 [← hx j]
      rw [map_sum,inner_sum]
      simp only [Matrix.mul_apply,Matrix.of_apply,map_smul,inner_smul_right,mul_comm]
    rw [coefficientDet,hM,Matrix.det_mul]
    rfl
  · left
    apply Matrix.det_eq_zero_of_not_linearIndependent_cols
    intro h
    let L : V →ₗ[ℂ] (Fin m → ℂ) :=
      LinearMap.pi fun i => (innerSL ℂ (y i)).toLinearMap.comp S.toLinearMap
    have he : (fun j => (Matrix.of (fun i j => inner ℂ (y i) ((S ∘L T) (x j))))ᵀ j) =
        L ∘ f := by
      funext j i
      rfl
    rw [he] at h
    exact hf (LinearIndependent.of_comp L h)

private def coefficientValues (m : ℕ) (T : V →L[ℂ] W) : Set ℝ :=
  insert 0 {r | ∃ (x : Fin m → V) (y : Fin m → W), Orthonormal ℂ x ∧ Orthonormal ℂ y ∧
    r = ‖coefficientDet T x y‖}

/-- Supremal absolute determinant over two orthonormal frames of size m. -/
def volume (m : ℕ) (T : V →L[ℂ] W) : ℝ := sSup (coefficientValues m T)

private theorem zero_mem (m : ℕ) (T : V →L[ℂ] W) : 0 ∈ coefficientValues m T :=
  Set.mem_insert _ _

variable [CompleteSpace W]

private theorem values_le_product (m : ℕ) (T : V →L[ℂ] W) {r : ℝ}
    (hr : r ∈ coefficientValues m T) : r ≤ ∏ i : Fin m, singular T i := by
  rcases hr with rfl | ⟨x,y,hx,hy,rfl⟩
  · exact prod_nonneg (fun _ _ => singular_nonneg _ _)
  · exact coefficient_det_le T x y hx hy

private theorem values_bddAbove (m : ℕ) (T : V →L[ℂ] W) : BddAbove (coefficientValues m T) :=
  ⟨_,fun _ hr => values_le_product m T hr⟩

theorem volume_nonneg (m : ℕ) (T : V →L[ℂ] W) : 0 ≤ volume m T :=
  le_csSup (values_bddAbove m T) (zero_mem m T)

theorem volume_le_product (m : ℕ) (T : V →L[ℂ] W) :
    volume m T ≤ ∏ i : Fin m, singular T i :=
  csSup_le ⟨0,zero_mem m T⟩ (fun _ hr => values_le_product m T hr)

theorem coefficient_le_volume (m : ℕ) (T : V →L[ℂ] W) (x : Fin m → V) (y : Fin m → W)
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) : ‖coefficientDet T x y‖ ≤ volume m T :=
  le_csSup (values_bddAbove m T) (Or.inr ⟨x,y,hx,hy,rfl⟩)

variable [CompleteSpace V]

theorem coefficient_comp_le (S : V →L[ℂ] W) (T : U →L[ℂ] V) {m : ℕ}
    (x : Fin m → U) (y : Fin m → W) (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ‖coefficientDet (S ∘L T) x y‖ ≤ volume m S * volume m T := by
  rcases coefficient_comp_factor S T x y with h | ⟨z,hz,h⟩
  · rw [h,norm_zero]
    exact mul_nonneg (volume_nonneg _ _) (volume_nonneg _ _)
  · rw [h,norm_mul]
    exact mul_le_mul (coefficient_le_volume m S z y hz hy) (coefficient_le_volume m T x z hx hz)
      (norm_nonneg _) (volume_nonneg _ _)

theorem volume_comp_le (m : ℕ) (S : V →L[ℂ] W) (T : U →L[ℂ] V) :
    volume m (S ∘L T) ≤ volume m S * volume m T := by
  apply csSup_le ⟨0,zero_mem m (S ∘L T)⟩
  rintro _ (rfl | ⟨x,y,hx,hy,rfl⟩)
  · exact mul_nonneg (volume_nonneg _ _) (volume_nonneg _ _)
  · exact coefficient_comp_le S T x y hx hy

theorem volume_pow_le (m n : ℕ) (T : V →L[ℂ] V) :
    volume m (T^n) ≤ (volume m T)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    refine (volume_le_product m 1).trans ?_
    exact prod_le_one₀ (fun i _ => singular_nonneg _ i) (fun i _ =>
      (singular_le_norm (1 : V →L[ℂ] V) i).trans ContinuousLinearMap.norm_id_le)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (volume_comp_le m (T^n) T).trans (mul_le_mul_of_nonneg_right ih (volume_nonneg m T))

theorem coefficient_pow_le (m n : ℕ) (T : V →L[ℂ] V) (x y : Fin m → V)
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ‖coefficientDet (T^n) x y‖ ≤ (∏ i : Fin m, singular T i)^n :=
  (coefficient_le_volume m (T^n) x y hx hy).trans
    ((volume_pow_le m n T).trans
      (pow_le_pow_left₀ (volume_nonneg m T) (volume_le_product m T) _))

/-- In full finite dimension the upper bound on the maximal determinant
is attained, by using an orthonormal basis on both sides. -/
theorem volume_full_dim_eq [FiniteDimensional ℂ V] (m : ℕ) (T : V →L[ℂ] V)
    (hm : Module.finrank ℂ V = m) : volume m T = ∏ i : Fin m, singular T i := by
  apply le_antisymm (volume_le_product m T)
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hm)
  have hM : T.toLinearMap.toMatrix b.toBasis b.toBasis =
      Matrix.of (fun i j => inner ℂ (b i) (T (b j))) := by
    ext i j
    rw [LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]
    rfl
  have h := coefficient_le_volume m T b b b.orthonormal b.orthonormal
  rw [coefficientDet,← hM,LinearMap.det_toMatrix,determinant_eq T hm] at h
  exact h

/-- In full finite dimension the power bound applies directly to the
product of the approximation numbers of the power. -/
theorem singular_product_pow_full_dim [FiniteDimensional ℂ V] (m n : ℕ) (T : V →L[ℂ] V)
    (hm : Module.finrank ℂ V = m) :
    (∏ i : Fin m, singular (T^n) i) ≤ (∏ i : Fin m, singular T i)^n := by
  rw [← volume_full_dim_eq m (T^n) hm,← volume_full_dim_eq m T hm]
  exact volume_pow_le m n T

#check coefficient_comp_factor
#check volume_le_product
#check volume_comp_le
#check volume_pow_le
#check coefficient_pow_le
#check volume_full_dim_eq
#check singular_product_pow_full_dim
#print axioms coefficient_comp_factor
#print axioms volume_le_product
#print axioms volume_comp_le
#print axioms volume_pow_le
#print axioms coefficient_pow_le
#print axioms volume_full_dim_eq
#print axioms singular_product_pow_full_dim

end HilbertPolya.Spectral.Translation.OperatorVolumePower
