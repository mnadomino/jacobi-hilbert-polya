import Spectral.OperatorArithmetic
import Spectral.OperatorProjections
import Spectral.OperatorTruncation

/-! The quotient convolution as an orthogonal compression on the even ambient space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HilbertPolya.Spectral.Translation.OperatorSection
open MeasureTheory OperatorEven OperatorKernelInv InnerProductSpace Filter Topology

def fixed : Submodule ℂ X := (reflect - ContinuousLinearMap.id ℂ X).ker
abbrev E := ↥fixed

instance closed_fixed : IsClosed (fixed : Set X) :=
  (reflect - ContinuousLinearMap.id ℂ X).isClosed_ker

theorem fixed_iff (x : X) : x ∈ fixed ↔ reflect x = x := sub_eq_zero

def flipIso : X →ₗᵢ[ℂ] X where
  toLinearMap := reflect.toLinearMap
  norm_map' x := by
    change ‖reflect x‖ = ‖x‖
    have hn : MeasureTheory.MeasurePreserving (fun t : ℝ => -t) MeasureTheory.volume MeasureTheory.volume := by
      refine ⟨measurable_neg, ?_⟩
      simp
    have hw : Measurable weight := by unfold weight; fun_prop
    have hp : MeasureTheory.MeasurePreserving (fun t : ℝ => -t) μ μ := by
      refine ⟨measurable_neg, ?_⟩
      ext s hs
      unfold μ
      rw [MeasureTheory.Measure.map_apply hn.measurable hs,
        MeasureTheory.withDensity_apply _ (hn.measurable hs),
        MeasureTheory.withDensity_apply _ hs, ← hn.setLIntegral_comp_preimage hs hw]
      simp [weight]
    have hx : reflect x = MeasureTheory.Lp.compMeasurePreserving _ hp x :=
      MeasureTheory.Lp.ext ((reflect_ae x).trans
        (MeasureTheory.Lp.coeFn_compMeasurePreserving _ hp).symm)
    rw [hx, MeasureTheory.Lp.norm_compMeasurePreserving]

def rep (y : Y Theta.K) : X := ((I Theta.K).quotientEquivOrthogonal y).val

theorem rep_q (y : Y Theta.K) : q Theta.K (rep y) = y := by
  let z := (I Theta.K).quotientEquivOrthogonal y
  exact ((I Theta.K).quotientEquivOrthogonal_symm_eq_mk z.val z.property).symm.trans
    ((I Theta.K).quotientEquivOrthogonal.symm_apply_apply y)

theorem rep_fixed (y : EvenSpace) : rep y.val ∈ fixed := by
  have hy := (mem_evenPart Theta.reflect_K _).mp y.property
  have hz : reflect (rep y.val) ∈ (I Theta.K)ᗮ := by
    intro x hx
    have hr : reflect x ∈ I Theta.K := by
      rw [← q_zero_iff, ← R_q Theta.reflect_K, (q_zero_iff _ _).mpr hx, map_zero]
    have he : inner ℂ (reflect x) (rep y.val) = 0 :=
      ((I Theta.K).quotientEquivOrthogonal y.val).property _ hr
    have ht : inner ℂ (reflect (reflect x)) (reflect (rep y.val)) = 0 :=
      (flipIso.inner_map_map (reflect x) (rep y.val)).trans he
    rwa [reflect_twice] at ht
  have hq : q Theta.K (reflect (rep y.val)) = y.val := by
    rw [← R_q Theta.reflect_K, rep_q, hy]
  apply (fixed_iff _).mpr
  exact (congrArg Subtype.val (((I Theta.K).quotientEquivOrthogonal_mk _ hz).symm.trans
    (congrArg (I Theta.K).quotientEquivOrthogonal hq)))

def J : EvenSpace →ₗᵢ[ℂ] E where
  toFun y := ⟨rep y.val, rep_fixed y⟩
  map_add' a b := Subtype.ext (congrArg (fun z : ↥(I Theta.K)ᗮ => z.val)
    ((I Theta.K).quotientEquivOrthogonal.map_add a.val b.val))
  map_smul' c a := Subtype.ext (congrArg (fun z : ↥(I Theta.K)ᗮ => z.val)
    ((I Theta.K).quotientEquivOrthogonal.map_smul c a.val))
  norm_map' a := (I Theta.K).quotientEquivOrthogonal.norm_map a.val

def D : E →L[ℂ] EvenSpace :=
  ((q Theta.K).comp fixed.subtypeL).codRestrict _ fun x =>
    (mem_evenPart Theta.reflect_K _).mpr (by
      change R Theta.reflect_K (q Theta.K x.val) = _
      rw [R_q, (fixed_iff _).mp x.property]
      rfl)

theorem retract (y : EvenSpace) : D (J y) = y := Subtype.ext (rep_q _)

theorem residual (x : E) : x.val - (J (D x)).val ∈ rationalSpan Theta.K := by
  rw [rationalSpan_eq Theta.reflect_K]
  refine ⟨(q_zero_iff _ _).mp ?_, fixed.sub_mem x.property (J (D x)).property⟩
  rw [map_sub, sub_eq_zero]
  exact (rep_q (D x).val).symm

theorem perp (y : EvenSpace) : (J y).val ∈ (rationalSpan Theta.K)ᗮ := by
  rw [rationalSpan_eq Theta.reflect_K]
  exact Submodule.orthogonal_le inf_le_left
    ((I Theta.K).quotientEquivOrthogonal y.val).property

def Q : E →L[ℂ] E := J.toContinuousLinearMap.comp D

theorem Q_val (x : E) : (Q x).val = x.val - (rationalSpan Theta.K).starProjection x.val := by
  rw [Submodule.eq_starProjection_of_mem_orthogonal' (residual x) (perp (D x))
    (sub_add_cancel _ _).symm, sub_sub_cancel]
  rfl

theorem adj (y : EvenSpace) (x : E) : inner ℂ (J y) x = inner ℂ y (D x) := by
  rw [← J.inner_map_map y (D x), ← sub_eq_zero, ← inner_sub_right]
  exact (Submodule.mem_orthogonal' _ _).mp (perp y) _ (residual x)

#check rep_q
#print axioms rep_q
#check rep_fixed
#print axioms rep_fixed
#check retract
#print axioms retract
#check residual
#print axioms residual
#check perp
#print axioms perp
#check Q_val
#print axioms Q_val
#check adj
#print axioms adj
theorem commute (x : X) : reflect (weighted_v.conv x) = weighted_v.conv (reflect x) := by
  change reflect (∫ t, vc t • τ t x) = ∫ t, vc t • τ t (reflect x)
  rw [← reflect.integral_comp_comm (weighted_v.integrable x),
    ← integral_neg_eq_self (fun t => vc t • τ t (reflect x))]
  simp only [map_smul,reflect_translate,vc,v_neg]

def C : E →L[ℂ] E :=
  (weighted_v.conv.comp fixed.subtypeL).codRestrict _ fun x =>
    (fixed_iff _).mpr ((commute x.val).trans (congrArg weighted_v.conv
      ((fixed_iff _).mp x.property)))

theorem intertwine (x : E) : D (C x) = A (D x) := by
  apply Subtype.ext
  rw [A_eq]
  exact q_conv x.val

def B : E →L[ℂ] E := Q ∘L C ∘L Q

theorem split (x : E) : B x = J (A (D x)) := by
  change J (D (C (J (D x)))) = _
  rw [intertwine, retract]

theorem on_range (y : EvenSpace) : B (J y) = J (A y) := by rw [split, retract]

theorem on_span (x : E) (hx : x.val ∈ rationalSpan Theta.K) : B x = 0 := by
  rw [rationalSpan_eq Theta.reflect_K] at hx
  have h : D x = 0 := Subtype.ext ((q_zero_iff _ _).mpr hx.1)
  rw [split, h, map_zero, map_zero]

theorem nuclear :
    ∃ u v : ℕ → E, Summable (fun n => ‖u n‖ * ‖v n‖) ∧
      HasSum (fun n => rankOne ℂ (u n) (v n)) B := by
  obtain ⟨u,v,h,hs⟩ := OperatorArithmetic.nuclear
  refine ⟨fun n => J (u n), fun n => J (v n), by simpa only [J.norm_map] using h, ?_⟩
  have ha : Summable (fun n => rankOne ℂ (J (u n)) (J (v n))) :=
    Summable.of_norm (by simpa only [norm_rankOne, J.norm_map] using h)
  suffices eq : (∑' n, rankOne ℂ (J (u n)) (J (v n))) = B from eq ▸ ha.hasSum
  apply ContinuousLinearMap.ext
  intro x
  rw [split]
  have ht := (hs.mapL (ContinuousLinearMap.apply ℂ EvenSpace (D x))).mapL J.toContinuousLinearMap
  apply (ha.hasSum.mapL (ContinuousLinearMap.apply ℂ E x)).unique
  refine ht.congr_fun ?_
  intro n
  symm
  change J (rankOne ℂ (u n) (v n) (D x)) = rankOne ℂ (J (u n)) (J (v n)) x
  rw [rankOne_apply, rankOne_apply, map_smul, adj]

#check commute
#print axioms commute
#check intertwine
#print axioms intertwine
#check split
#print axioms split
#check on_range
#print axioms on_range
#check on_span
#print axioms on_span
#check nuclear
#print axioms nuclear
end HilbertPolya.Spectral.Translation.OperatorSection
