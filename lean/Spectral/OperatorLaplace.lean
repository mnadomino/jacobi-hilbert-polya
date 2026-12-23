import Spectral.OperatorGenerator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-! The quotient generator has dense domain and closed graph.
The strong Laplace integral is a two-sided inverse of G - w for Im w > 1.
All vector integrals are taken after evaluation on a fixed vector. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace HilbertPolya.Spectral.Translation

variable {K : X} {y z : Y K}

/-- Signed interval integral of an orbit. -/
def primitive (y : Y K) (t : ℝ) := ∫ s in (0 : ℝ)..t, U K s y

theorem primitive_deriv (y : Y K) (t : ℝ) :
    HasDerivAt (primitive y) (U K t y) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_U K y).intervalIntegrable _ _)
    (continuous_U K y).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_U K y).continuousAt

theorem U_primitive (y : Y K) (u t : ℝ) :
    U K u (primitive y t) = primitive y (t+u) - primitive y u := by
  unfold primitive
  rw [← (U K u).intervalIntegral_comp_comm ((continuous_U K y).intervalIntegrable 0 t),
    intervalIntegral.integral_interval_sub_left ((continuous_U K y).intervalIntegrable _ _)
      ((continuous_U K y).intervalIntegrable _ _)]
  simp_rw [U_add, add_comm u]
  simpa only [zero_add] using
    (intervalIntegral.integral_comp_add_right (a := 0) (b := t) (fun s => U K s y) u)

theorem primitive_hasG (y : Y K) (t : ℝ) :
    HasG (primitive y t) (Complex.I⁻¹ • (U K t y - y)) := by
  have hd := (primitive_deriv y (t+0)).comp_const_add t 0
  rw [HasG, smul_inv_smul₀ Complex.I_ne_zero]
  simpa only [U_primitive, add_zero, U_zero] using hd.fun_sub (primitive_deriv y 0)

/-- The slopes of the primitive lie in the domain, and tend to y at zero. -/
theorem dense_domain (K : X) : Dense (domain K : Set (Y K)) := by
  intro y
  have hd := primitive_deriv y 0
  rw [U_zero] at hd
  apply mem_closure_of_tendsto hd.tendsto_slope_zero
  refine Eventually.of_forall fun t => ?_
  exact (domain K).smul_of_tower_mem _ ((domain K).sub_mem
    (mem_domain.mpr ⟨_, primitive_hasG _ _⟩) (mem_domain.mpr ⟨_, primitive_hasG _ _⟩))

/-- Continuous dependence of the interval integral on its initial vector. -/
private def primitiveMap (K : X) (t : ℝ) : Y K →L[ℂ] Y K :=
  LinearMap.mkContinuous
    { toFun := fun y => primitive y t
      map_add' := fun y z => by
        simp only [primitive, map_add]
        exact intervalIntegral.integral_add ((continuous_U K y).intervalIntegrable _ _)
          ((continuous_U K z).intervalIntegrable _ _)
      map_smul' := fun c y => by simp [primitive] }
    (Real.exp |t| * |t|) (by
      intro y
      change ‖primitive y t‖ ≤ _
      unfold primitive
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := Real.exp |t| * ‖y‖) ?_).trans_eq (by rw [sub_zero]; ring)
      intro x hx
      apply (U K x).le_of_opNorm_le
      refine (norm_U K x).trans (Real.exp_le_exp.mpr ?_)
      rcases Set.mem_uIoc.mp hx with hx | hx
      · rw [abs_of_pos hx.1, abs_of_pos (hx.1.trans_le hx.2)]
        exact hx.2
      · rw [abs_of_nonpos hx.2, abs_of_neg (hx.1.trans_le hx.2)]
        exact neg_le_neg hx.1.le)

/-- A characterization of the graph by bounded maps at fixed times. -/
theorem hasG_iff_integral : HasG y z ↔
    ∀ t : ℝ, Complex.I • primitive z t = U K t y - y := by
  constructor
  · intro h t
    have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (fun x _ => h.orbit x)
      (((continuous_U K z).const_smul Complex.I).intervalIntegrable _ _)
    simpa only [primitive, intervalIntegral.integral_smul, U_zero] using hd
  · intro h
    have he : (fun t => U K t y) = fun t => Complex.I • primitive z t + y :=
      funext fun t => (eq_add_of_sub_eq (h t).symm)
    rw [HasG, he]
    simpa only [U_zero] using ((primitive_deriv z 0).fun_const_smul Complex.I).add_const y

theorem closed_graph (K : X) :
    IsClosed {p : Y K × Y K | HasG p.1 p.2} := by
  simp_rw [hasG_iff_integral, Set.ofPred_forall]
  refine isClosed_iInter fun t => ?_
  exact isClosed_eq (((primitiveMap K t).continuous.comp continuous_snd).const_smul Complex.I)
    (((U K t).continuous.comp continuous_fst).sub continuous_fst)

/-- Evaluate the exponential times U(-t) on a single vector before integrating. -/
def damped (w : ℂ) (y : Y K) (t : ℝ) :=
  Complex.exp (Complex.I * w * t) • U K (-t) y

theorem norm_damped_le (w : ℂ) (y : Y K) {t : ℝ} (ht : 0 ≤ t) :
    ‖damped w y t‖ ≤ Real.exp ((1-w.im)*t) * ‖y‖ := by
  rw [damped, norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left ((U K (-t)).le_of_opNorm_le (norm_U K _) y)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, abs_neg, abs_of_nonneg ht]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

variable {w : ℂ}

theorem damped_integrable (hw : 1 < w.im) (y : Y K) :
    IntegrableOn (damped w y) (Set.Ioi 0) := by
  have hc : Continuous (damped w y) :=
    (show Continuous (fun t : ℝ => Complex.exp (Complex.I * w * t)) by fun_prop).smul
      ((continuous_U K y).comp continuous_neg)
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (sub_neg.mpr hw) 0).mul_const ‖y‖)
    hc.aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => norm_damped_le w y (le_of_lt ht)

private theorem laplace_bound (hw : 1 < w.im) (y : Y K) :
    ‖Complex.I • ∫ t in Set.Ioi 0, damped w y t‖ ≤ (w.im-1)⁻¹ * ‖y‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hw) 0).mul_const ‖y‖)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => norm_damped_le w y
      (le_of_lt ht))).trans_eq ?_
  rw [integral_mul_const, integral_exp_mul_Ioi (sub_neg.mpr hw)]
  rw [mul_zero, Real.exp_zero, show 1 - w.im = -(w.im-1) from (neg_sub _ _).symm,
    neg_div_neg_eq, one_div]

/-- The strong Laplace integral, defined in the open half-plane Im w > 1. -/
def D (K : X) (w : ℂ) (hw : 1 < w.im) : Y K →L[ℂ] Y K :=
  LinearMap.mkContinuous
    { toFun := fun y => Complex.I • ∫ t in Set.Ioi 0, damped w y t
      map_add' := fun y z => by
        have h (t : ℝ) : damped w (y + z) t = damped w y t + damped w z t := by
          simp only [damped, map_add, smul_add]
        simp_rw [h]
        rw [integral_add (damped_integrable hw y) (damped_integrable hw z), smul_add]
      map_smul' := fun c y => by
        have h (t : ℝ) : damped w (c • y) t = c • damped w y t := by
          rw [damped, map_smul, smul_comm, damped]
        simp_rw [h]
        rw [integral_smul, smul_comm]
        rfl }
    (w.im-1)⁻¹ (laplace_bound hw)

theorem D_apply (hw : 1 < w.im) (y : Y K) :
    D K w hw y = Complex.I • ∫ t in Set.Ioi 0, damped w y t := rfl

theorem D_tendsto (hw : 1 < w.im) (y : Y K) :
    Tendsto (fun T : ℝ => Complex.I • ∫ t in (0 : ℝ)..T, damped w y t)
      atTop (𝓝 (D K w hw y)) :=
  (intervalIntegral_tendsto_integral_Ioi 0 (damped_integrable hw y)
    tendsto_id).const_smul Complex.I

theorem norm_D (K : X) (hw : 1 < w.im) : ‖D K w hw‖ ≤ (w.im-1)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hw.le))
    (laplace_bound hw)

theorem U_D (hw : 1 < w.im) (v : ℝ) (y : Y K) :
    U K v (D K w hw y) = D K w hw (U K v y) := by
  rw [D_apply, D_apply, map_smul, ← (U K v).integral_comp_comm (damped_integrable hw y)]
  simp only [damped, map_smul, U_add, add_comm v]

private theorem damped_deriv (w : ℂ) (h : HasG y z) (t : ℝ) :
    HasDerivAt (damped w y) (-Complex.I • damped w (z - w • y) t) t := by
  have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * w * s))
      (Complex.exp (Complex.I * w * t) * (Complex.I * w)) t := by
    simpa only [mul_one] using
      (((hasDerivAt_id' (t : ℂ)).const_mul (Complex.I * w)).cexp.comp_ofReal)
  have hu : HasDerivAt (fun s => U K (-s) y) (-(Complex.I • U K (-t) z)) t := by
    simpa only [zero_sub] using (h.orbit (0-t)).comp_const_sub 0 t
  have eq : -Complex.I • damped w (z - w • y) t =
      Complex.exp (Complex.I * w * t) • (-(Complex.I • U K (-t) z)) +
      (Complex.exp (Complex.I * w * t) * (Complex.I * w)) • U K (-t) y := by
    rw [damped, map_sub, map_smul]
    module
  rw [eq]
  exact he.fun_smul hu

/-- Integration of the damped orbit derivative gives the left inverse on the domain. -/
theorem HasG.laplace (h : HasG y z) (hw : 1 < w.im) :
    D K w hw (z - w • y) = y := by
  let f' := fun t => -Complex.I • damped w (z - w • y) t
  have hi : IntegrableOn f' (Set.Ioi 0) :=
    Integrable.smul (-Complex.I) (damped_integrable hw (z - w • y))
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (f := damped w y) (fun t _ => damped_deriv w h t) hi (damped_integrable hw y)
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => damped_deriv w h t) hi ht
  have hz : damped w y 0 = y := by simp [damped, U_zero]
  rw [D_apply]
  simpa only [f', integral_neg, integral_smul, neg_smul, hz, zero_sub, neg_inj] using eq

theorem HasG.apply_D (h : HasG y z) (hw : 1 < w.im) :
    HasG (D K w hw y) (D K w hw z) := by
  have hd : HasDerivAt (fun t => D K w hw (U K t y)) (D K w hw (Complex.I • z)) 0 :=
    ((D K w hw).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (show HasDerivAt _ _ _ from h)
  simpa only [HasG, U_D, map_smul] using hd

/-- First on differentiable vectors, then on all vectors by graph closedness. -/
theorem hasG_D (hw : 1 < w.im) (y : Y K) :
    HasG (D K w hw y) (y + w • D K w hw y) := by
  refine (dense_domain K).induction (P := fun x =>
    HasG (D K w hw x) (x + w • D K w hw x)) ?_ ?_ y
  · rintro x ⟨z,h⟩
    have eq := h.laplace hw
    rw [map_sub, map_smul, sub_eq_iff_eq_add] at eq
    rw [← eq]
    exact h.apply_D hw
  · exact (closed_graph K).preimage ((D K w hw).continuous.prodMk
      (continuous_id.add ((D K w hw).continuous.const_smul w)))

theorem D_mem_domain (hw : 1 < w.im) (y : Y K) : D K w hw y ∈ domain K :=
  mem_domain.mpr ⟨_, hasG_D hw y⟩

theorem G_D (hw : 1 < w.im) (y : Y K) :
    G K ⟨D K w hw y, D_mem_domain hw y⟩ - w • D K w hw y = y := by
  rw [(G_eq_iff _).mpr (hasG_D hw y), add_sub_cancel_right]

theorem D_G (hw : 1 < w.im) (y : domain K) :
    D K w hw (G K y - w • y.val) = y.val :=
  (has_G y).laplace hw

theorem range_D (K : X) (hw : 1 < w.im) :
    Set.range (D K w hw) = (domain K : Set (Y K)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact D_mem_domain hw x
  · intro hy
    exact ⟨_, D_G hw ⟨y, hy⟩⟩

#check HasG.laplace
#print axioms HasG.laplace
#check HasG.apply_D
#print axioms HasG.apply_D
#check hasG_D
#print axioms hasG_D
#check D_mem_domain
#print axioms D_mem_domain
#check G_D
#print axioms G_D
#check D_G
#print axioms D_G
#check range_D
#print axioms range_D

#check norm_damped_le
#print axioms norm_damped_le
#check damped_integrable
#print axioms damped_integrable
#check D_apply
#print axioms D_apply
#check D_tendsto
#print axioms D_tendsto
#check norm_D
#print axioms norm_D
#check U_D
#print axioms U_D

#check primitive_deriv
#print axioms primitive_deriv
#check U_primitive
#print axioms U_primitive
#check primitive_hasG
#print axioms primitive_hasG
#check dense_domain
#print axioms dense_domain
#check hasG_iff_integral
#print axioms hasG_iff_integral
#check closed_graph
#print axioms closed_graph

end HilbertPolya.Spectral.Translation
