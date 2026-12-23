import Spectral.OperatorLower
import Spectral.OperatorCompactD

/-! Index zero for the bounded resolvent pencil of paper/quotient.tex §2.4. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorLower
open Set Metric
open scoped InnerProductSpace

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- If A differs from an isomorphism e by a map into V, restrict A ∘ e⁻¹ to V.
Its image is exactly the kernel of the quotient map on V, and its kernel
is isomorphic to the kernel of A. No closed range assumption is used. -/
theorem finite_perturbation (A : E →ₗ[ℂ] E) (e : E ≃ₗ[ℂ] E)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (h : ∀ x, A x - e x ∈ V) :
    FiniteDimensional ℂ A.ker ∧ FiniteDimensional ℂ (E ⧸ A.range) ∧
      Module.finrank ℂ A.ker = Module.finrank ℂ (E ⧸ A.range) := by
  let j : V →ₗ[ℂ] E := e.symm.toLinearMap.comp V.subtype
  have ej (x : V) : e (j x) = x.val := e.apply_symm_apply _
  have hj (x : V) : A (j x) ∈ V := by
    have hw := h (j x)
    rw [ej] at hw
    exact (V.sub_mem_iff_left x.property).mp hw
  let B : V →ₗ[ℂ] V := (A.comp j).codRestrict V hj
  have el (x : E) (hx : A x ∈ V) : e x ∈ V :=
    (V.sub_mem_iff_right hx).mp (h x)
  let k : B.ker →ₗ[ℂ] A.ker := (j.comp B.ker.subtype).codRestrict A.ker fun x => by
    exact congrArg Subtype.val (show B x.val = 0 from x.property)
  have ki : Function.Injective k := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    rw [← ej, ← ej y.val]
    exact congrArg e (congrArg Subtype.val he)
  have ks : Function.Surjective k := by
    intro x
    have hx : A x.val = 0 := x.property
    let y : V := ⟨e x.val, el x.val (by rw [hx]; exact V.zero_mem)⟩
    have hy : j y = x.val := e.symm_apply_apply _
    have hy' : B y = 0 := Subtype.ext (show A (j y) = 0 by rw [hy, hx])
    exact ⟨⟨y,hy'⟩, Subtype.ext hy⟩
  let q : V →ₗ[ℂ] (E ⧸ A.range) := A.range.mkQ.comp V.subtype
  have qs : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := A.range.mkQ_surjective y
    let t := e.symm x
    have ht : e t = x := e.apply_symm_apply _
    refine ⟨⟨e t - A t, by simpa only [neg_sub] using V.neg_mem (h t)⟩,?_⟩
    change A.range.mkQ (e t - A t) = _
    have ha : A.range.mkQ (A t) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨t,rfl⟩
    rw [map_sub, ha, sub_zero, ht]
  have eq : q.ker = B.range := by
    ext x
    change A.range.mkQ x.val = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y,hy⟩
      let z : V := ⟨e y,el y (hy.symm ▸ x.property)⟩
      exact ⟨z,Subtype.ext ((congrArg A (e.symm_apply_apply y)).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨j y,rfl⟩
  have hf := FiniteDimensional.of_surjective k ks
  have hc := FiniteDimensional.of_surjective q qs
  refine ⟨hf,hc,?_⟩
  have hq := q.finrank_range_add_finrank_ker
  rw [eq, LinearMap.range_eq_top.mpr qs, finrank_top] at hq
  rw [← (LinearEquiv.ofBijective k ⟨ki,ks⟩).finrank_eq]
  exact Nat.add_left_cancel (B.finrank_range_add_finrank_ker.trans (by rw [add_comm, hq]))

end Algebra

#check finite_perturbation
#print axioms finite_perturbation

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Project the image of the unit ball onto the span of a finite half-net.
The resulting finite rank correction makes the rest invertible. -/
private theorem compact_split (K : E →L[ℂ] E) (hK : IsCompactOperator K) :
    ∃ (e : E ≃L[ℂ] E) (V : Submodule ℂ E), FiniteDimensional ℂ V ∧
      ∀ x, x + K x - e x ∈ V := by
  obtain ⟨S,hS,hi⟩ := (isCompactOperator_iff_image_closedBall_subset_compact
    K.toLinearMap zero_lt_one).mp hK
  obtain ⟨t,_,ht,hcover⟩ := hS.finite_cover_balls (by norm_num : (0 : ℝ) < 1/2)
  let V := Submodule.span ℂ t
  let _ : FiniteDimensional ℂ V := Module.Finite.span_of_finite ℂ ht
  let R := V.starProjection ∘L K - K
  have hR : ‖R‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
    intro x hx
    have hmem : K x ∈ S := hi ⟨x,by simp [mem_closedBall, hx],rfl⟩
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover hmem)
    obtain ⟨hyt,hd⟩ := mem_iUnion.mp hy
    rw [mem_ball,dist_eq_norm] at hd
    change ‖V.starProjection (K x) - K x‖ ≤ _
    rw [norm_sub_rev, Submodule.starProjection_minimal]
    let z : V := ⟨y,Submodule.subset_span hyt⟩
    exact (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ z).trans hd.le
  let e := ContinuousLinearEquiv.ofUnit (Units.oneSub R (by linarith : ‖R‖ < 1))
  refine ⟨e,V,inferInstance,fun x => ?_⟩
  change x + K x - (x - (V.starProjection (K x) - K x)) ∈ V
  rw [show x + K x - (x - (V.starProjection (K x) - K x)) = V.starProjection (K x) by abel]
  exact V.starProjection_apply_mem _

theorem index_zero_id_add_compact (K : E →L[ℂ] E) (hK : IsCompactOperator K) :
    FiniteDimensional ℂ (ContinuousLinearMap.id ℂ E + K).ker ∧
    FiniteDimensional ℂ (E ⧸ (ContinuousLinearMap.id ℂ E + K).range) ∧
    Module.finrank ℂ (ContinuousLinearMap.id ℂ E + K).ker =
      Module.finrank ℂ (E ⧸ (ContinuousLinearMap.id ℂ E + K).range) := by
  obtain ⟨e,V,hV,h⟩ := compact_split K hK
  exact finite_perturbation (ContinuousLinearMap.id ℂ E + K).toLinearMap e.toLinearEquiv V h

end Hilbert

/-- The full bounded pencil is balanced, including a = w. -/
theorem indexZero {w : ℂ} (hw : 1 < w.im) : IndexZero w hw := by
  have h (a : ℂ) := index_zero_id_add_compact ((w-a) • D Theta.K w hw)
    ((Blaschke.compact_D hw).smul (w-a))
  exact ⟨fun a => (h a).2.1,fun a => (h a).2.2⟩

#check index_zero_id_add_compact
#print axioms index_zero_id_add_compact
#check indexZero
#print axioms indexZero

end HilbertPolya.Spectral.Translation.OperatorLower
