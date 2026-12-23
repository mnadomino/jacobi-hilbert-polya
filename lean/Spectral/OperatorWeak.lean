import Spectral.OperatorStart
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral

/-! Forward domain implication in paper/quotient.tex §2.2.
The real parameter translates by x ↦ x-u. Test pairings are bilinear
and use Lebesgue measure, even though the orbit derivative is in X. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace HilbertPolya.Spectral.Translation

theorem volume_le_μ : (volume : Measure ℝ) ≤ μ := by
  refine (withDensity_one.symm.le).trans (withDensity_mono ?_)
  refine ae_of_all _ fun x => ?_
  change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.cosh (2*x))
  rw [← ENNReal.ofReal_one, Real.cosh_eq]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [Real.add_one_le_exp (2*x), Real.add_one_le_exp (-(2*x))])

theorem memLp_volume (g : X) : MemLp g 2 volume :=
  (Lp.memLp g).mono_measure volume_le_μ

theorem locallyIntegrable_X (g : X) : LocallyIntegrable g volume :=
  (memLp_volume g).locallyIntegrable (by norm_num)

theorem integrable_mul_test (g : X) {φ : ℝ → ℂ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) : Integrable (fun x : ℝ => g x * φ x) :=
  (memLp_volume g).integrable_mul (hc.memLp_of_hasCompactSupport (p := 2) hs)

private theorem le_one_smul_μ : (volume : Measure ℝ) ≤ (1 : ℝ≥0∞) • μ := by
  simpa using volume_le_μ

/-- Restrict the norm to ordinary L², then pair with the conjugated test. -/
def weakTest {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) : X →L[ℝ] ℂ :=
  let h : MemLp (fun x => conj (φ x)) 2 volume :=
    (show Continuous (fun x => conj (φ x)) by fun_prop).memLp_of_hasCompactSupport
      (hs.comp_left (g := conj) (map_zero _))
  ((innerSL ℂ (h.toLp _)).restrictScalars ℝ).comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top le_one_smul_μ)

theorem weakTest_apply {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) (g : X) :
    weakTest hc hs g = ∫ x : ℝ, g x * φ x := by
  have h : MemLp (fun x => conj (φ x)) 2 volume :=
    (show Continuous (fun x => conj (φ x)) by fun_prop).memLp_of_hasCompactSupport
      (hs.comp_left (g := conj) (map_zero _))
  change inner ℂ (h.toLp _) (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top le_one_smul_μ g) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp,
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top le_one_smul_μ g] with x hx hg
  rw [RCLike.inner_apply, hx, hg, starRingEnd_self_apply]

theorem integral_translate_test (g : X) (φ : ℝ → ℂ) (u : ℝ) :
    (∫ x : ℝ, τ u g x * φ x) = ∫ x : ℝ, g x * φ (x+u) := by
  rw [← integral_sub_right_eq_self (fun x : ℝ => g x * φ (x+u)) u]
  apply integral_congr_ae
  filter_upwards [(translate_ae u g).filter_mono (ae_mono volume_le_μ)] with x hx
  rw [hx, sub_add_cancel]

/-- The derivative on the translated test has one common compact support bound for |u| ≤ 1. -/
theorem hasDerivAt_translate_test (g : X) {φ : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    HasDerivAt (fun u : ℝ => ∫ x : ℝ, τ u g x * φ x) (∫ x : ℝ, g x * deriv φ x) 0 := by
  have hd := hc.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous hd
  let S := (fun p : ℝ × ℝ => p.1 - p.2) '' (tsupport (deriv φ) ×ˢ Icc (-1 : ℝ) 1)
  have hS : IsCompact S := (hs.deriv.prod isCompact_Icc).image (by fun_prop)
  have hb : Integrable (S.indicator (fun x : ℝ => ‖g x‖ * C)) :=
    IntegrableOn.integrable_indicator
      (((locallyIntegrable_X g).integrableOn_isCompact hS).norm.mul_const C) hS.measurableSet
  simp_rw [integral_translate_test]
  have hm := (memLp_volume g).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (u x : ℝ) => g x * φ (x+u))
    (F' := fun (u x : ℝ) => g x * deriv φ (x+u))
    (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall fun u =>
      hm.mul (hc.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa using integrable_mul_test g hc.continuous hs)
    (hm.mul (hd.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun x u hu => by
      rw [norm_mul]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      have hn : x+u ∉ tsupport (deriv φ) := fun h =>
        hx ⟨(x+u,u), ⟨h, hu⟩, add_sub_cancel_right x u⟩
      rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hn, norm_zero, mul_zero])
    hb (ae_of_all _ fun x u _ =>
      (((hc.differentiable (by simp) (x+u)).hasDerivAt.comp_const_add x u).const_mul (g x)))
  simpa using h.2

/-- Distributional differentiation for X, using all complex smooth compact tests.
Both integrals exist by integrable_mul_test, also applied to the test derivative. -/
def HasWeakDeriv (g d : X) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x : ℝ, d x * φ x) = -(∫ x : ℝ, g x * deriv φ x)

theorem integral_orbit_deriv_test {g v : X} (h : HasDerivAt (fun u : ℝ => τ u g) v 0)
    {φ : ℝ → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x : ℝ, v x * φ x) = ∫ x : ℝ, g x * deriv φ x := by
  have hd := (weakTest hc.continuous hs).hasFDerivAt.comp_hasDerivAt 0 h
  simp only [Function.comp_def, weakTest_apply] at hd
  exact hd.unique (hasDerivAt_translate_test g hc hs)

/-- For translations g(x-u), the spatial weak derivative is the negative orbit derivative. -/
theorem hasWeakDeriv_of_hasDerivAt {g v : X} (h : HasDerivAt (fun u : ℝ => τ u g) v 0) :
    HasWeakDeriv g (-v) := by
  intro φ hc hs
  rw [← integral_orbit_deriv_test h hc hs, ← weakTest_apply hc.continuous hs,
    ← weakTest_apply hc.continuous hs, map_neg]

theorem exists_weakDeriv_of_differentiableAt {g : X}
    (h : DifferentiableAt ℝ (fun u : ℝ => τ u g) 0) :
    ∃ d : X, HasWeakDeriv g d ∧ HasDerivAt (fun u : ℝ => τ u g) (-d) 0 :=
  ⟨_, hasWeakDeriv_of_hasDerivAt h.hasDerivAt, by simpa only [neg_neg] using h.hasDerivAt⟩

#check volume_le_μ
#print axioms volume_le_μ
#check memLp_volume
#print axioms memLp_volume
#check locallyIntegrable_X
#print axioms locallyIntegrable_X
#check integrable_mul_test
#print axioms integrable_mul_test
#check weakTest
#print axioms weakTest
#check weakTest_apply
#print axioms weakTest_apply
#check integral_translate_test
#print axioms integral_translate_test
#check hasDerivAt_translate_test
#print axioms hasDerivAt_translate_test
#check HasWeakDeriv
#print axioms HasWeakDeriv
#check integral_orbit_deriv_test
#print axioms integral_orbit_deriv_test
#check hasWeakDeriv_of_hasDerivAt
#print axioms hasWeakDeriv_of_hasDerivAt
#check exists_weakDeriv_of_differentiableAt
#print axioms exists_weakDeriv_of_differentiableAt

end HilbertPolya.Spectral.Translation
