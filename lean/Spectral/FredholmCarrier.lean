import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The finite-rank determinant is unchanged on enlargement of its carrier. -/
noncomputable section
set_option autoImplicit false

namespace HilbertPolya.Spectral.FredholmCarrier

open LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def affine {S : Submodule K V} (f : V →ₗ[K] V) (hS : range f ≤ S) (c : K) :
    S →ₗ[K] S :=
  1 + c • f.restrict (fun x _ => hS (mem_range_self f x))

@[simp]
theorem coe_affine_apply {S : Submodule K V} (f : V →ₗ[K] V)
    (hS : range f ≤ S) (c : K) (x : S) :
    ((affine f hS c x : S) : V) = (x : V) + c • f x := rfl

theorem det_affine_mono (f : V →ₗ[K] V) {S T : Submodule K V}
    [FiniteDimensional K T] (hST : S ≤ T) (hS : range f ≤ S) (c : K) :
    (affine f hS c).det = (affine f (hS.trans hST) c).det := by
  let W : Submodule K T := S.comap T.subtype
  let E : T →ₗ[K] T := affine f (hS.trans hST) c
  have hW : W ≤ W.comap E := by
    intro x hx
    change ((E x : T) : V) ∈ S
    rw [show E = affine f (hS.trans hST) c from rfl, coe_affine_apply]
    exact S.add_mem hx (S.smul_mem _ (hS (mem_range_self f (x : V))))
  have hQ : W.mapQ W E hW = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := W.mkQ_surjective x
    change W.mkQ (E x) = W.mkQ x
    have hx : E x - x ∈ W := by
      change ((E x : T) : V) - (x : V) ∈ S
      rw [show E = affine f (hS.trans hST) c from rfl, coe_affine_apply, add_sub_cancel_left]
      exact S.smul_mem _ (hS (mem_range_self f (x : V)))
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero W).2 hx)
  let incl : S →ₗ[K] W :=
    (Submodule.inclusion hST).codRestrict W fun x => x.property
  let e : S ≃ₗ[K] W := LinearEquiv.ofBijective incl
    ⟨fun x y hxy => Subtype.ext (congrArg (fun w : W => ((w : T) : V)) hxy),
      fun w => ⟨⟨((w : T) : V), w.property⟩, rfl⟩⟩
  have hC : E.restrict hW = e.toLinearMap ∘ₗ affine f hS c ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    apply Subtype.ext
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change ((E ((e x : W) : T) : T) : V) = ((affine f hS c x : S) : V)
    dsimp only [E]
    rw [coe_affine_apply, coe_affine_apply]
    rfl
  change _ = E.det
  rw [E.det_eq_det_mul_det W hW, hQ, show (1 : (T ⧸ W) →ₗ[K] (T ⧸ W)) = LinearMap.id from rfl,
    LinearMap.det_id, mul_one, hC, LinearMap.det_conj]

theorem det_affine_independent (f : V →ₗ[K] V) {S T : Submodule K V}
    [FiniteDimensional K S] [FiniteDimensional K T]
    (hS : range f ≤ S) (hT : range f ≤ T) (c : K) :
    (affine f hS c).det = (affine f hT c).det :=
  (det_affine_mono f (T := S ⊔ T) le_sup_left hS c).trans
    (det_affine_mono f (T := S ⊔ T) le_sup_right hT c).symm

/-- Determinant of the identity plus a scalar multiple of a finite-rank map. -/
def finiteDet (f : V →ₗ[K] V) (c : K) : K :=
  (affine f (S := range f) le_rfl c).det

theorem finiteDet_eq_carrier (f : V →ₗ[K] V) {S : Submodule K V}
    [FiniteDimensional K S] (hS : range f ≤ S) (c : K) :
    finiteDet f c = (affine f hS c).det :=
  det_affine_mono f hS le_rfl c

#print axioms det_affine_mono
#print axioms det_affine_independent
#print axioms finiteDet_eq_carrier

end HilbertPolya.Spectral.FredholmCarrier
