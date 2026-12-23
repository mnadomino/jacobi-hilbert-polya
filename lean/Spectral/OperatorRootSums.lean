import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Complex.Basic

open scoped BigOperators DirectSum

namespace OperatorRootSums

theorem finrank_iSup {I W : Type*} [Fintype I] [AddCommGroup W] [Module ℂ W]
    (V : I → Submodule ℂ W) [∀ i, FiniteDimensional ℂ (V i)]
    (h : iSupIndep V) :
    Module.finrank ℂ ↥(⨆ i, V i) = ∑ i, Module.finrank ℂ (V i) := by
  classical
  let f := DFinsupp.lsum ℕ (fun i => (V i).subtype)
  have hr : LinearMap.range f = ⨆ i, V i :=
    (Submodule.iSup_eq_range_dfinsupp_lsum V).symm
  let g : (⨁ i, V i) →ₗ[ℂ] ↥(⨆ i, V i) :=
    f.codRestrict _ (fun x => hr ▸ LinearMap.mem_range_self f x)
  have hinj : Function.Injective g := by
    intro x y hxy
    apply h.dfinsupp_lsum_injective
    exact congrArg Subtype.val hxy
  have hsurj : Function.Surjective g := by
    intro y
    have hy : (y : W) ∈ LinearMap.range f := by
      rw [hr]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let e := LinearEquiv.ofBijective g ⟨hinj, hsurj⟩
  calc
    Module.finrank ℂ ↥(⨆ i, V i) = Module.finrank ℂ (⨁ i, V i) := e.finrank_eq.symm
    _ = ∑ i, Module.finrank ℂ (V i) := Module.finrank_directSum ℂ _

theorem generalized_sum {I W : Type*} [Fintype I] [AddCommGroup W] [Module ℂ W]
    (T : Module.End ℂ W) (e : I → ℂ) (he : Function.Injective e)
    [∀ i, FiniteDimensional ℂ (T.maxGenEigenspace (e i))] :
    Module.finrank ℂ ↥(⨆ i, T.maxGenEigenspace (e i)) =
      ∑ i, Module.finrank ℂ (T.maxGenEigenspace (e i)) :=
  finrank_iSup _ ((T.independent_genEigenspace ⊤).comp he)

#print axioms finrank_iSup
#print axioms generalized_sum

end OperatorRootSums
