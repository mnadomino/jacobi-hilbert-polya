import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.Order

/-! Arithmetic completion in the conventions of paper/introduction.tex.
The two pole terms in `completedRiemannZeta_eq` contribute +1 after
multiplication by s(s-1). No information on zero locations enters here. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic
open Complex Filter Topology
open scoped ComplexConjugate

def xi (s : ℂ) : ℂ := 1 / 2 * (s * (s - 1) * completedRiemannZeta₀ s + 1)

def Xi (z : ℂ) : ℂ := xi (1 / 2 + I * z)

theorem xi_eq_completed {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    xi s = 1 / 2 * s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have h : 1 - s ≠ 0 := sub_ne_zero.mpr h₁.symm
  field_simp
  ring

theorem xi_eq_zeta {s : ℂ} (hs : 0 < s.re) (h₁ : s ≠ 1) :
    xi s = 1 / 2 * s * (s - 1) * (Real.pi : ℂ) ^ (-s / 2) *
      Gamma (s / 2) * riemannZeta s := by
  have h₀ : s ≠ 0 := ne_of_apply_ne re (by simpa using hs.ne')
  rw [xi_eq_completed h₀ h₁, riemannZeta_def_of_ne_zero h₀]
  have hg := Gammaℝ_ne_zero_of_re_pos hs
  rw [mul_assoc (1 / 2 * s * (s - 1)) _ (Gamma _), ← Gammaℝ_def]
  field_simp

theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]
theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

theorem differentiable_xi : Differentiable ℂ xi :=
  (differentiable_const _).mul
    (((differentiable_id.mul (differentiable_id.sub (differentiable_const _))).mul
      differentiable_completedZeta₀).add (differentiable_const _))

theorem differentiable_Xi : Differentiable ℂ Xi :=
  differentiable_xi.comp ((differentiable_const _).add
    ((differentiable_const _).mul differentiable_id))

theorem analyticAt_Xi (z : ℂ) : AnalyticAt ℂ Xi z := differentiable_Xi.analyticAt z

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  rw [xi, xi, completedRiemannZeta₀_one_sub]
  ring

theorem Xi_neg (z : ℂ) : Xi (-z) = Xi z := by
  unfold Xi
  rw [show (1 : ℂ) / 2 + I * -z = 1 - (1 / 2 + I * z) by ring, xi_one_sub]

theorem Xi_half_I : Xi (I / 2) = 1 / 2 := by
  rw [Xi, ← mul_div_assoc, I_mul_I, neg_div, add_neg_cancel, xi_zero]

theorem Xi_ne_zero : Xi ≠ 0 := by
  intro h
  have e := Xi_half_I
  rw [h, Pi.zero_apply] at e
  norm_num at e

/-- Reflection of an analytic germ. The slope at the reflected point is conjugated. -/
theorem analyticAt_reflect {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (fun w ↦ conj (f (conj w))) z := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [continuous_conj.continuousAt.eventually hf] with w hw
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] w) (𝓝[≠] (conj w)) :=
    continuous_conj.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hu he ↦ hu ((starRingEnd ℂ).injective he))
  have hd := (hasDerivAt_iff_tendsto_slope.mp hw.hasDerivAt).comp ht
  refine (show HasDerivAt _ (conj (deriv f (conj w))) w from ?_).differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  rw [show slope (fun w ↦ conj (f (conj w))) w =
      fun x ↦ (conj (f (conj x)) - conj (f (conj w))) / (x - w) from
    funext (slope_def_field _ _)]
  simpa only [Function.comp_def, slope_def_field, map_div₀, map_sub, conj_conj]
    using (continuous_conj.tendsto _).comp hd

private theorem xi_reflect_right {s : ℂ} (h : 1 < s.re) : conj (xi (conj s)) = xi s := by
  have hc : 1 < (conj s).re := by rwa [conj_re]
  have hz : conj (riemannZeta (conj s)) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_cpow hc, conj_tsum, zeta_eq_tsum_one_div_nat_cpow h]
    exact tsum_congr fun n ↦ by
      rw [map_div₀, map_one, ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]
  have hp : conj ((Real.pi : ℂ) ^ (-(conj s) / 2)) = (Real.pi : ℂ) ^ (-s / 2) := by
    simpa [map_ofNat] using (conj_cpow (Real.pi : ℂ) (-s / 2)
      (by rw [arg_ofReal_of_nonneg Real.pi_pos.le]; positivity)).symm
  have hg : conj (Gamma (conj s / 2)) = Gamma (s / 2) := by
    rw [← Gamma_conj]
    simp [map_ofNat]
  rw [xi_eq_zeta (zero_lt_one.trans hc) (ne_of_apply_ne re (by simpa using hc.ne')),
    xi_eq_zeta (zero_lt_one.trans h) (ne_of_apply_ne re (by simpa using h.ne'))]
  simp only [map_mul, hp, hg, hz]
  simp [map_ofNat]

theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  have h : AnalyticOnNhd ℂ (fun w ↦ conj (xi (conj w))) Set.univ :=
    fun _ _ ↦ analyticAt_reflect (differentiable_xi.analyticAt _)
  have e := h.eq_of_eventuallyEq (g := xi) (z₀ := 2)
    (fun _ _ ↦ differentiable_xi.analyticAt _)
    (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by simp)) (fun _ hw ↦ xi_reflect_right hw))
  simpa using (congrFun e (conj s)).symm

theorem Xi_conj (z : ℂ) : Xi (conj z) = conj (Xi z) := by
  rw [← Xi_neg (conj z), Xi, Xi, ← xi_conj]
  simp [map_ofNat]

#check xi_eq_completed
#check xi_eq_zeta
#check xi_one_sub
#check xi_conj
#check Xi_half_I
#check analyticAt_Xi
#check differentiable_Xi
#check Xi_ne_zero
#check Xi_neg
#check Xi_conj
#print axioms xi_eq_completed
#print axioms xi_eq_zeta
#print axioms xi_one_sub
#print axioms xi_conj
#print axioms Xi_half_I
#print axioms analyticAt_Xi
#print axioms differentiable_Xi
#print axioms Xi_ne_zero
#print axioms Xi_neg
#print axioms Xi_conj

end HilbertPolya.Spectral.Arithmetic
