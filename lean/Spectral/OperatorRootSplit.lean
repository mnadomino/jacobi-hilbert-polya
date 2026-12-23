import Spectral.OperatorGramCut
import Mathlib.LinearAlgebra.Eigenspace.Basic

set_option autoImplicit false

namespace HilbertPolya.Spectral.OperatorRootSplit

open Module End

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem root_eq_zero_on {A : End ℂ E} {V : Submodule ℂ E}
    (hV : ∀ x ∈ V, A x ∈ V) {z : ℂ}
    (he : ∀ x ∈ V, A x = z • x → x = 0)
    {x : E} (hxV : x ∈ V) (hx : x ∈ A.genEigenspace z ⊤) : x = 0 := by
  obtain ⟨n, hn⟩ := mem_genEigenspace_top.mp hx
  clear hx
  revert x
  induction n with
  | zero => intro x _ hx; simpa only [pow_zero, LinearMap.mem_ker, Module.End.one_apply] using hx
  | succ n ih =>
    intro x hx hn
    let F : End ℂ E := A - z • 1
    have hFx : F x ∈ V := V.sub_mem (hV x hx) (V.smul_mem z hx)
    have hFn : F x ∈ LinearMap.ker (F ^ n) := by
      simpa only [F, pow_succ, Module.End.mul_apply, LinearMap.mem_ker] using hn
    have h0 := ih hFx hFn
    change A x - z • x = 0 at h0
    exact he x hx (sub_eq_zero.mp h0)

theorem root_projection {A P : End ℂ E} (hAP : Commute A P) (hP : P * P = P)
    {z : ℂ} (he : ∀ x, P x = 0 → A x = z • x → x = 0) :
    A.genEigenspace z ⊤ ≤ P.range := by
  have hpc : Commute A (1 - P) := (Commute.one_right A).sub_right hAP
  intro x hx
  have hx0 : (1-P) x ∈ A.genEigenspace z ⊤ := mapsTo_genEigenspace_of_comm hpc z ⊤ hx
  have hxP : (1-P) x ∈ P.ker := by
    change P (x - P x) = 0
    rw [map_sub, ← Module.End.mul_apply, hP, sub_self]
  have h0 := root_eq_zero_on (V := P.ker) (fun y hy => by
    change P (A y) = 0
    rw [← Module.End.mul_apply, ← hAP.eq, Module.End.mul_apply]
    simp [show P y = 0 from hy]) (fun y hy => he y hy) hxP hx0
  exact ⟨x, (sub_eq_zero.mp h0).symm⟩

theorem root_projection_zero {A P : End ℂ E} (hAP : Commute A P)
    {z : ℂ} (he : ∀ x ∈ P.range, A x = z • x → x = 0) :
    A.genEigenspace z ⊤ ≤ P.ker := by
  intro x hx
  have hx' : P x ∈ A.genEigenspace z ⊤ := mapsTo_genEigenspace_of_comm hAP z ⊤ hx
  apply root_eq_zero_on (V := P.range) _ he ⟨x, rfl⟩ hx'
  rintro _ ⟨y, rfl⟩
  exact ⟨A y, DFunLike.congr_fun hAP.eq.symm y⟩

#print axioms root_eq_zero_on
#print axioms root_projection
#print axioms root_projection_zero
end HilbertPolya.Spectral.OperatorRootSplit