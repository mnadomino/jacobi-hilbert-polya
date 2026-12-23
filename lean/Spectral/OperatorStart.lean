import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Bounded translations on the weighted space and the closed orbit quotient.
    No arithmetic information about the generating vector enters these maps. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace HilbertPolya.Spectral.Translation

open Real (exp)

def weight (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2 * Real.cosh (2*x))

def μ : Measure ℝ := volume.withDensity weight

abbrev X := Lp ℂ 2 μ

theorem weight_add (x u : ℝ) :
    weight (x+u) ≤ ENNReal.ofReal (exp (2*|u|)) * weight x := by
  unfold weight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.cosh_eq, Real.cosh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_add (exp _), ← Real.exp_add, ← Real.exp_add]
  exact add_le_add (Real.exp_le_exp.mpr (by linarith [le_abs_self u]))
    (Real.exp_le_exp.mpr (by linarith [neg_le_abs u]))

/-- A single change of variables covers translation and reflection. -/
private theorem push_le {f : ℝ → ℝ} (hf : MeasurePreserving f volume volume)
    {r : ℝ} (h : ∀ x, weight x ≤ ENNReal.ofReal (exp (2*r)) * weight (f x)) :
    μ.map f ≤ ENNReal.ofReal (exp (2*r)) • μ := by
  have hw : Measurable weight := by
    unfold weight
    fun_prop
  apply Measure.le_iff.mpr
  intro s hs
  unfold μ
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul,
    ← hf.setLIntegral_comp_preimage hs hw, ← lintegral_const_mul _ (show Measurable (fun x => weight (f x)) from hw.comp hf.measurable)]
  exact lintegral_mono h

private structure Change (f : ℝ → ℝ) (r : ℝ) : Prop where
  meas : Measurable f
  bound : μ.map f ≤ ENNReal.ofReal (exp (2*r)) • μ

namespace Change

variable {f : ℝ → ℝ} {r : ℝ} (h : Change f r)

theorem quasi (h : Change f r) : Measure.QuasiMeasurePreserving f μ μ :=
  ⟨h.meas, Measure.absolutelyContinuous_of_le_smul h.bound⟩

theorem pres (h : Change f r) : MeasurePreserving f μ (μ.map f) := ⟨h.meas, rfl⟩

def raw (h : Change f r) (g : X) : X :=
  Lp.compMeasurePreserving f h.pres
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h.bound g)

theorem raw_ae (g : X) : h.raw g =ᵐ[μ] g ∘ f :=
  (Lp.coeFn_compMeasurePreserving _ h.pres).trans
    (h.pres.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top h.bound g))

theorem raw_bound (g : X) : ‖h.raw g‖ ≤ exp r * ‖g‖ := by
  unfold raw
  rw [Lp.norm_compMeasurePreserving]
  apply ContinuousLinearMap.le_of_opNorm_le
  refine (Lp.norm_LpToLpOfMeasureLeSMul_le ENNReal.ofReal_ne_top h.bound).trans ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_mul]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  exact le_of_eq (congrArg exp (by ring))

def pull (h : Change f r) : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := h.raw
      map_add' := fun a b => by
        apply Lp.ext
        refine ((h.raw_ae _).trans (h.quasi.ae_eq_comp (Lp.coeFn_add a b))).trans ?_
        exact ((Lp.coeFn_add _ _).trans ((h.raw_ae a).add (h.raw_ae b))).symm
      map_smul' := fun c a => by
        apply Lp.ext
        refine ((h.raw_ae _).trans (h.quasi.ae_eq_comp (Lp.coeFn_smul c a))).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul c (h.raw a)).symm
        filter_upwards [h.raw_ae a] with x hx
        exact congrArg (c • ·) hx.symm }
    (exp r) h.raw_bound

theorem pair {f' : ℝ → ℝ} {s : ℝ} (k : Change f' s) (g : X) :
    h.pull (k.pull g) =ᵐ[μ] (fun x => g (f' (f x))) :=
  (h.raw_ae _).trans (h.quasi.ae_eq_comp (k.raw_ae g))

end Change

private theorem shift (u : ℝ) : Change (fun x => x - u) |u| := by
  have h := measurePreserving_sub_right (volume : Measure ℝ) u
  exact ⟨h.measurable, push_le h fun x => by simpa using weight_add (x-u) u⟩

private theorem flip : Change Neg.neg 0 := by
  have h : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    simpa using Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)
  exact ⟨h.measurable, push_le h fun x => by simp [weight]⟩

def τ (u : ℝ) : X →L[ℂ] X := (shift u).pull

def reflect : X →L[ℂ] X := flip.pull

theorem translate_ae (u : ℝ) (g : X) : τ u g =ᵐ[μ] fun x => g (x-u) :=
  (shift u).raw_ae g

theorem translate_rep (u : ℝ) {g : X} {a : ℝ → ℂ} (ha : g =ᵐ[μ] a) :
    τ u g =ᵐ[μ] fun x => a (x-u) :=
  (translate_ae u g).trans ((shift u).quasi.ae_eq_comp ha)

theorem reflect_ae (g : X) : reflect g =ᵐ[μ] fun x => g (-x) := flip.raw_ae g

theorem norm_translate (u : ℝ) : ‖τ u‖ ≤ exp |u| :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (shift u).raw_bound

theorem translate_zero (g : X) : τ 0 g = g := by
  apply Lp.ext
  simpa using translate_ae 0 g

theorem translate_add (u v : ℝ) (g : X) : τ u (τ v g) = τ (u+v) g := by
  apply Lp.ext
  refine ((shift u).pair (shift v) g).trans (EventuallyEq.trans ?_ (translate_ae (u+v) g).symm)
  exact Eventually.of_forall fun x => congrArg g (sub_sub x u v)

theorem reflect_twice (g : X) : reflect (reflect g) = g := by
  apply Lp.ext
  simpa [reflect] using flip.pair flip g

theorem reflect_translate (u : ℝ) (g : X) :
    reflect (τ u g) = τ (-u) (reflect g) := by
  apply Lp.ext
  refine (flip.pair (shift u) g).trans (EventuallyEq.trans ?_ ((shift (-u)).pair flip g).symm)
  exact Eventually.of_forall fun x => congrArg g (show -x-u = -(x - -u) by ring)

/-- Closed complex span of the entire orbit, with its inherited topology. -/
def I (K : X) : Submodule ℂ X :=
  (Submodule.span ℂ (Set.range fun u => τ u K)).topologicalClosure

instance closedI (K : X) : IsClosed (I K : Set X) :=
  Submodule.isClosed_topologicalClosure _

abbrev Y (K : X) := X ⧸ I K

def q (K : X) : X →L[ℂ] Y K := (I K).mkQL

theorem q_surj (K : X) : Function.Surjective (q K) :=
  Submodule.Quotient.mk_surjective (I K)

theorem q_zero_iff (K g : X) : q K g = 0 ↔ g ∈ I K :=
  Submodule.Quotient.mk_eq_zero _

theorem orbit_mem (K : X) (u : ℝ) : τ u K ∈ I K :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, rfl⟩)

private theorem invariant {K : X} (T : X →L[ℂ] X)
    (h : ∀ u, T (τ u K) ∈ I K) : I K ≤ (q K ∘L T).ker := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (q K ∘L T).isClosed_ker
  rintro _ ⟨u, rfl⟩
  exact (q_zero_iff K _).mpr (h u)

private def descend {K : X} (T : X →L[ℂ] X) (h : ∀ u, T (τ u K) ∈ I K) :
    Y K →L[ℂ] Y K :=
  (I K).liftQL (q K ∘L T) (invariant T h)

private theorem descend_bound {K : X} (T : X →L[ℂ] X)
    (h : ∀ u, T (τ u K) ∈ I K) : ‖descend T h‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  let z := (I K).quotientEquivOrthogonal y
  have hz : q K z.val = y := by
    exact ((I K).quotientEquivOrthogonal_symm_eq_mk z.val z.property).symm.trans
      ((I K).quotientEquivOrthogonal.symm_apply_apply y)
  calc
    ‖descend T h y‖ = ‖descend T h (q K z.val)‖ := by rw [hz]
    _ ≤ ‖T z.val‖ := Submodule.Quotient.norm_mk_le (I K) _
    _ ≤ ‖T‖ * ‖z.val‖ := T.le_opNorm _
    _ = ‖T‖ * ‖y‖ := congrArg (‖T‖ * ·) ((I K).quotientEquivOrthogonal.norm_map y)

def U (K : X) (u : ℝ) : Y K →L[ℂ] Y K :=
  descend (τ u) fun v => by rw [translate_add]; exact orbit_mem _ _

theorem U_q (K : X) (u : ℝ) (g : X) : U K u (q K g) = q K (τ u g) := rfl

theorem norm_U (K : X) (u : ℝ) : ‖U K u‖ ≤ exp |u| :=
  (descend_bound _ _).trans (norm_translate u)

theorem U_zero (K : X) (y : Y K) : U K 0 y = y := by
  obtain ⟨g,rfl⟩ := q_surj K y
  rw [U_q, translate_zero]

theorem U_add (K : X) (u v : ℝ) (y : Y K) :
    U K u (U K v y) = U K (u+v) y := by
  obtain ⟨g,rfl⟩ := q_surj K y
  rw [U_q, U_q, U_q, translate_add]

theorem U_neg (K : X) (u : ℝ) (y : Y K) : U K (-u) (U K u y) = y := by
  rw [U_add, neg_add_cancel, U_zero]

variable {K : X} (hK : reflect K = K)

def R (hK : reflect K = K) : Y K →L[ℂ] Y K :=
  descend reflect fun v => by rw [reflect_translate, hK]; exact orbit_mem _ _

theorem R_q (g : X) : R hK (q K g) = q K (reflect g) := rfl

theorem R_twice (y : Y K) : R hK (R hK y) = y := by
  obtain ⟨g,rfl⟩ := q_surj K y
  rw [R_q, R_q, reflect_twice]

theorem norm_R (y : Y K) : ‖R hK y‖ = ‖y‖ := by
  have ht : ‖reflect‖ ≤ 1 := by
    rw [← Real.exp_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le flip.raw_bound
  have hb : ‖R hK‖ ≤ 1 := (descend_bound _ _).trans ht
  have ha (x : Y K) : ‖R hK x‖ ≤ ‖x‖ := by
    simpa using (R hK).le_of_opNorm_le hb x
  exact le_antisymm (ha y) (by simpa only [R_twice] using ha (R hK y))

theorem R_U_R (u : ℝ) (y : Y K) : R hK (U K u (R hK y)) = U K (-u) y := by
  obtain ⟨g,rfl⟩ := q_surj K y
  rw [R_q, U_q, R_q, U_q, reflect_translate, reflect_twice]

def reflection (hK : reflect K = K) : Y K ≃ₗᵢ[ℂ] Y K where
  toLinearEquiv := { (R hK).toLinearMap with
    invFun := R hK
    left_inv := R_twice hK
    right_inv := R_twice hK }
  norm_map' := norm_R hK

def evenPart (hK : reflect K = K) : Submodule ℂ (Y K) :=
  (R hK - ContinuousLinearMap.id ℂ (Y K)).ker

instance even_closed (hK : reflect K = K) : IsClosed (evenPart hK : Set (Y K)) :=
  (R hK - ContinuousLinearMap.id ℂ (Y K)).isClosed_ker

theorem mem_evenPart (y : Y K) : y ∈ evenPart hK ↔ R hK y = y :=
  sub_eq_zero

example (K : X) : InnerProductSpace ℂ (Y K) := inferInstance
example (K : X) : CompleteSpace (Y K) := inferInstance

#check weight_add
#print axioms weight_add
#check translate_ae
#print axioms translate_ae
#check translate_rep
#print axioms translate_rep
#check reflect_ae
#print axioms reflect_ae
#check norm_translate
#print axioms norm_translate
#check q_zero_iff
#print axioms q_zero_iff
#check U_q
#print axioms U_q
#check norm_U
#print axioms norm_U
#check U_zero
#print axioms U_zero
#check U_add
#print axioms U_add
#check U_neg
#print axioms U_neg
#check R_q
#print axioms R_q
#check R_twice
#print axioms R_twice
#check norm_R
#print axioms norm_R
#check R_U_R
#print axioms R_U_R
#check reflection
#print axioms reflection
#check mem_evenPart
#print axioms mem_evenPart

end HilbertPolya.Spectral.Translation
