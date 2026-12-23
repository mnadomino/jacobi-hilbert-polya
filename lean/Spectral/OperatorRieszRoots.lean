import Spectral.OperatorAdjointRoot
import Spectral.OperatorAnnulus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HilbertPolya.Spectral.OperatorRieszRoots

open Metric spectrum ContinuousLinearMap Module End
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_range_finite (D : H →L[ℂ] H) [FiniteDimensional ℂ D.toLinearMap.range] :
    FiniteDimensional ℂ (star D).toLinearMap.range := by
  let R := D.toLinearMap.range
  let : CompleteSpace R := FiniteDimensional.complete ℂ R
  let A : H →L[ℂ] R := D.codRestrict R (fun x => ⟨x, rfl⟩)
  have he : R.subtypeL ∘L A = D := by ext x; rfl
  have hle : D.adjoint.toLinearMap.range ≤ A.adjoint.toLinearMap.range := by
    rw [← he, adjoint_comp]
    exact LinearMap.range_comp_le_range _ _
  exact Submodule.finiteDimensional_of_le hle

/- The algebraic-closure proof follows Mathlib.Analysis.Complex.Polynomial.Basic
   (Chris Hughes, Junyan Xu and Yury Kudryashov, Apache-2.0). The narrow imports
   avoid pulling in that module's additional Galois theory. -/
local instance : IsAlgClosed ℂ := by
  apply IsAlgClosed.of_exists_root
  intro f _ hf
  have hd : 0 < f.degree := Polynomial.degree_pos_of_irreducible hf
  by_contra! h
  have hlim : Filter.Tendsto (fun z : ℂ => (f.eval z)⁻¹)
      (Filter.cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    apply Filter.tendsto_inv₀_cobounded.comp
    simpa only [tendsto_norm_atTop_iff_cobounded] using
      f.tendsto_norm_atTop hd tendsto_norm_cobounded_atTop
  have hv (z : ℂ) : (f.eval z)⁻¹ = 0 :=
    (f.differentiable.inv h).apply_eq_of_tendsto_cocompact z hlim
  have hzero : f = Polynomial.C 0 := Polynomial.funext fun z =>
    inv_injective (by simp [hv])
  simp [hzero] at hd

private theorem range_invariant {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A P : End ℂ V} (hcomm : Commute A P) :
    ∀ x ∈ P.range, A x ∈ P.range := by
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  have hmul : (P * A) y = (A * P) y := DFunLike.congr_fun hcomm.eq.symm y
  exact LinearMap.mem_range.mpr ⟨A y, (show P (A y) = A (P y) from hmul).trans
    (congrArg (fun v : V => A v) hy)⟩

private theorem range_fixed {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P : End ℂ V} (hP : P * P = P) {x : V} (hx : x ∈ P.range) :
    P x = x := by
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  have hmul : (P * P) y = P y := DFunLike.congr_fun hP y
  calc
    P x = P (P y) := congrArg (fun v : V => P v) hy.symm
    _ = P y := hmul
    _ = x := hy

private theorem invariant_le_of_roots {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : End ℂ V} {R W : Submodule ℂ V} [FiniteDimensional ℂ R]
    (hInv : ∀ x ∈ R, A x ∈ R)
    (hroot : ∀ z, R ⊓ genEigenspace A z ⊤ ≤ W) : R ≤ W := by
  let AR : End ℂ R := A.restrict hInv
  have hAR : A.comp R.subtype = R.subtype.comp AR := LinearMap.ext fun _ => rfl
  have hspan : (⨆ z : ℂ, genEigenspace AR z ⊤) = (⊤ : Submodule ℂ R) :=
    iSup_maxGenEigenspace_eq_top AR
  have hle : (⨆ z : ℂ, genEigenspace AR z ⊤) ≤ W.comap R.subtype := by
    apply iSup_le
    intro z w hw
    have hwR : R.subtype w ∈ R := w.property
    have hwA : R.subtype w ∈ genEigenspace A z ⊤ :=
      mapsTo_genEigenspace_of_comp R.subtype hAR z ⊤ hw
    exact hroot z ⟨hwR, hwA⟩
  rw [hspan] at hle
  intro x hx
  exact hle (show (⟨x, hx⟩ : R) ∈ (⊤ : Submodule ℂ R) from Submodule.mem_top)

private theorem range_eq_iSup {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A P : End ℂ V} (hcomm : Commute A P) (hP : P * P = P)
    [FiniteDimensional ℂ P.range] (c : ℂ → Prop)
    (hside : ∀ z, (c z → genEigenspace A z ⊤ ≤ P.range) ∧
      (¬ c z → genEigenspace A z ⊤ ≤ P.ker)) :
    P.range = ⨆ z : {z : ℂ // c z}, genEigenspace A z.val ⊤ := by
  let W : Submodule ℂ V := ⨆ z : {z : ℂ // c z}, genEigenspace A z.val ⊤
  have hback : W ≤ P.range := iSup_le fun z => (hside z.val).1 z.property
  have hfwd : P.range ≤ W := by
    apply invariant_le_of_roots (range_invariant hcomm)
    intro z x hx
    have hxR : x ∈ P.range := hx.1
    have hxA : x ∈ genEigenspace A z ⊤ := hx.2
    by_cases hz : c z
    · exact (le_iSup (fun q : {z : ℂ // c z} => genEigenspace A q.val ⊤) ⟨z, hz⟩) hxA
    · have hzero : P x = 0 := LinearMap.mem_ker.mp ((hside z).2 hz hxA)
      have hfix : P x = x := range_fixed hP hxR
      have hx0 : x = 0 := hfix.symm.trans hzero
      rw [hx0]
      exact W.zero_mem
  exact le_antisymm hfwd hback

theorem range_eq_roots {T : H →L[ℂ] H} (hc : IsCompactOperator T) {r : ℝ}
    (hr : 0 < r) (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    (star (Contours.outer r T)).toLinearMap.range =
      ⨆ z : {z : ℂ // r < ‖z‖}, genEigenspace (star T).toLinearMap z.val ⊤ := by
  let D := Contours.outer r T
  let P := (star D).toLinearMap
  let A := (star T).toLinearMap
  have hId : D * D = D := Contours.idempotent hr h
  let : FiniteDimensional ℂ D.toLinearMap.range :=
    Annulus.finite_of_compact_projection hId (Contours.compact hr h hc)
  let : FiniteDimensional ℂ P.range := adjoint_range_finite D
  have hId' : star D * star D = star D := by
    simpa only [star_mul] using congrArg star hId
  have hD' : star T * star D = star D * star T := by
    simpa only [star_mul] using (congrArg star (Contours.commutes hr h).eq).symm
  have hP : P * P = P := congrArg ContinuousLinearMap.toLinearMap hId'
  have hcomm : Commute A P := congrArg ContinuousLinearMap.toLinearMap hD'
  exact range_eq_iSup hcomm hP (fun z => r < ‖z‖) fun z =>
    ⟨(OperatorAdjointRoot.root_sides hr h z).1,
     fun hz => (OperatorAdjointRoot.root_sides hr h z).2 (le_of_not_gt hz)⟩
#print axioms adjoint_range_finite
#check range_eq_roots
#print axioms range_eq_roots
end HilbertPolya.Spectral.OperatorRieszRoots