import Mathlib.LinearAlgebra.Matrix.Block
import Spectral.OperatorPrimalBlockDet

/-! F03.2: determinant on an actual finite sum of full root spaces. -/

noncomputable section
set_option autoImplicit false

open Module End
open scoped BigOperators

namespace HilbertPolya.Spectral.Translation.OperatorPrimalFiniteDet

open OperatorPrimalBlockDet

/-- Determinants multiply on a finite product of blocks of possibly different dimensions. -/
theorem det_pi_blocks {K I : Type*} [Field K] [Fintype I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (f : ∀ i, End K (V i)) :
    LinearMap.det (LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))) =
      ∏ i, LinearMap.det (f i) := by
  classical
  let order := Fintype.equivFin I
  let : LinearOrder I := LinearOrder.lift' order order.injective
  let D (i : I) := Fin (finrank K (V i))
  let b (i : I) : Basis (D i) K (V i) := Module.finBasis K (V i)
  let p : End K (∀ i, V i) := LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))
  let M := LinearMap.toMatrix (Pi.basis b) (Pi.basis b) p
  let block : (Σ i, D i) → I := Sigma.fst
  have hM : M.BlockTriangular block := by
    rintro ⟨i, a⟩ ⟨j, d⟩ h
    have hji : j ≠ i := ne_of_lt h
    simp [M, p, LinearMap.toMatrix_apply', Pi.single_eq_of_ne hji.symm]
  change LinearMap.det p = _
  rw [← LinearMap.det_toMatrix (Pi.basis b), hM.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let e : D i ≃ {x // block x = i} :=
    { toFun := fun a => ⟨⟨i, a⟩, rfl⟩
      invFun := fun ⟨⟨j, a⟩, h⟩ => h ▸ a
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨j, a⟩, h⟩; change j = i at h; subst j; rfl }
  rw [← Matrix.det_reindex_self e.symm, ← LinearMap.det_toMatrix (b i)]
  congr 1
  ext a d
  simp [Matrix.toSquareBlock_def, e, M, p,
    LinearMap.toMatrix_apply']

/-- The supremum of invariant submodules inherits invariance. -/
theorem mapsTo_iSup {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) (W : I → Submodule K V)
    (h : ∀ i x, x ∈ W i → f x ∈ W i) :
    ∀ x ∈ ⨆ i, W i, f x ∈ ⨆ i, W i := by
  have hle : (⨆ i, W i) ≤ (⨆ i, W i).comap f :=
    iSup_le fun i _ hx => le_iSup W i (h i _ hx)
  exact fun _ hx => hle hx

/-- On the actual sum of independent invariant submodules the restricted
determinant is the product of the restricted determinants. -/
theorem det_restrict_iSup {K I V : Type*} [Field K] [Fintype I]
    [AddCommGroup V] [Module K V] (f : End K V) (W : I → Submodule K V)
    [∀ i, FiniteDimensional K (W i)] (hind : iSupIndep W)
    (h : ∀ i x, x ∈ W i → f x ∈ W i) :
    LinearMap.det (f.restrict (mapsTo_iSup f W h)) =
      ∏ i, LinearMap.det (f.restrict (h i)) := by
  classical
  let l : (∀ i, W i) →ₗ[K] V := LinearMap.lsum K (fun i => ↥(W i)) ℕ
    (fun i => (W i).subtype)
  have hl (x : ∀ i, W i) : l x = ∑ i, (x i : V) := by
    simp [l, LinearMap.lsum_apply]
  have hr : LinearMap.range l = ⨆ i, W i := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hl]
      exact Submodule.sum_mem _ (fun i _ => le_iSup W i (x i).property)
    · apply iSup_le
      intro i x hx
      refine ⟨Pi.single i ⟨x, hx⟩, ?_⟩
      exact LinearMap.lsum_piSingle K (fun j => ↥(W j)) ℕ (fun j => (W j).subtype) i ⟨x, hx⟩
  let g := l.codRestrict (⨆ i, W i) (fun x => hr ▸ LinearMap.mem_range_self l x)
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      have hs : l x = l y := congrArg Subtype.val hxy
      rw [hl, hl] at hs
      funext i
      exact Subtype.ext ((iSupIndep_iff_finsetSum_eq_imp_eq W).mp hind Finset.univ
        (fun i => (x i : V)) (fun i => (y i : V))
        (fun j _ => ⟨(x j).property, (y j).property⟩) hs i (Finset.mem_univ i))
    · intro y
      obtain ⟨x, hx⟩ : (y : V) ∈ LinearMap.range l := hr.symm ▸ y.property
      exact ⟨x, Subtype.ext hx⟩
  let e := LinearEquiv.ofBijective g hg
  let p : End K (∀ i, W i) :=
    LinearMap.pi (fun i => (f.restrict (h i)).comp (LinearMap.proj i))
  have hc : f.restrict (mapsTo_iSup f W h) =
      e.toLinearMap ∘ₗ p ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change f (l x) = l (p x)
    rw [hl, hl, map_sum]
    rfl
  rw [hc, LinearMap.det_conj]
  exact det_pi_blocks (fun i => f.restrict (h i))

private theorem affineInvariant {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) (μ : I → K) (c : K) (i : I) (x : V)
    (hx : x ∈ genEigenspace f (μ i) ⊤) :
    (1 - c • f) x ∈ genEigenspace f (μ i) ⊤ := by
  have hf := mapsTo_genEigenspace_of_comm (Commute.refl f) (μ i) ⊤ hx
  exact Submodule.sub_mem _ hx (Submodule.smul_mem _ c hf)

/-- The determinant of the inherited restriction of `1 - c • f` to the
supremum of the indicated full generalized eigenspaces. -/
def genSumDet {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) (μ : I → K) (c : K) : K :=
  LinearMap.det ((1 - c • f).restrict (mapsTo_iSup _ _ (affineInvariant f μ c)))

theorem genSum_det {K I V : Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V]
    (f : End K V) (μ : I → K) (hμ : Function.Injective μ) (c : K)
    [∀ i, FiniteDimensional K (genEigenspace f (μ i) ⊤)] :
    genSumDet f μ c = ∏ i, genBlockDet f (μ i) c := by
  unfold genSumDet
  rw [det_restrict_iSup (1 - c • f) (fun i => genEigenspace f (μ i) ⊤)
    ((f.independent_genEigenspace ⊤).comp hμ) (affineInvariant f μ c)]
  apply Finset.prod_congr rfl
  intro i _
  rfl

open Arithmetic OperatorEven OperatorKernelInv OperatorInvert

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

/-- Finite assemblies on the original operator, indexed by Xi zeros with
distinct inverse-square values. -/
theorem primalFinite_det {I : Type*} [Fintype I] (s : I → ℂ)
    (hs : ∀ i, s i ∈ XiZeros) (hμ : Function.Injective (fun i => inverseValue (s i))) (z : ℂ) :
    genSumDet A.toLinearMap (fun i => inverseValue (s i)) (z ^ 2) =
      ∏ i, (1 - z ^ 2 * inverseValue (s i)) ^ XiOrder (s i) := by
  have : ∀ i, FiniteDimensional ℂ (genEigenspace A.toLinearMap (inverseValue (s i)) ⊤) :=
    fun i => FiniteDimensional.of_finrank_pos
      ((OperatorArithmeticMultiplicity.root_order (hs i)).symm ▸ (XiOrder_pos_iff _).mpr (hs i))
  rw [genSum_det _ _ hμ]
  exact Finset.prod_congr rfl (fun i _ => primalBlock_det (hs i) z)

#print axioms det_pi_blocks
#print axioms mapsTo_iSup
#print axioms det_restrict_iSup
#print axioms genSumDet
#print axioms genSum_det
#print axioms primalFinite_det

end HilbertPolya.Spectral.Translation.OperatorPrimalFiniteDet
