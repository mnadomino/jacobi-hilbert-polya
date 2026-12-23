import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! A bound for the archimedean multiplier against Gaussian tests. -/

open Complex MeasureTheory Set Filter Topology

namespace HilbertPolya.Spectral.PrimeBands

private theorem norm_deriv_Gamma_bound {s : ℂ} (hs : 0 < s.re) :
    ‖deriv Gamma s‖ ≤ ∫ x : ℝ in Ioi 0,
      x ^ (s.re - 1) * ‖(Real.log x : ℂ) * Real.exp (-x)‖ := by
  have heq : Gamma =ᶠ[𝓝 s] GammaIntegral := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact Gamma_eq_integral hz
  rw [heq.deriv_eq, (hasDerivAt_GammaIntegral hs).deriv]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx), sub_re, one_re]

private theorem norm_Gamma_bound {s : ℂ} (hs : 0 < s.re) :
    ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx), sub_re, one_re,
    norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem norm_sin_bound (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  rw [sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_two]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp, norm_exp, mul_I_re, mul_I_re, neg_im, neg_neg, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr (le_abs_self _))
    (Real.exp_le_exp.mpr (neg_le_abs _))

/-- Uniform exponential growth on the line used in the Weil gamma term. -/
theorem digamma_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
    ‖Complex.digamma (1/4 + Complex.I*t/2)‖ ≤ C * Real.exp (Real.pi * |t|) := by
  let D := ∫ x : ℝ in Ioi 0,
    x ^ ((1 : ℝ) / 4 - 1) * ‖(Real.log x : ℂ) * Real.exp (-x)‖
  have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3/4)
  refine ⟨|D| * Real.Gamma (3/4) / Real.pi, by positivity, ?_⟩
  intro t
  let s : ℂ := 1/4 + I*t/2
  have hr : s.re = 1/4 := by simp [s, div_ofNat_re, mul_re]
  have hi : s.im = t/2 := by simp [s, div_ofNat_im, mul_im]
  have hr' : (1 - s).re = 3/4 := by rw [sub_re, one_re, hr]; norm_num
  have hs : 0 < s.re := by rw [hr]; norm_num
  have hs' : 0 < (1 - s).re := by rw [hr']; norm_num
  have hd : ‖deriv Gamma s‖ ≤ |D| := by
    apply le_trans _ (le_abs_self D)
    simpa only [hr, D] using norm_deriv_Gamma_bound hs
  have hg : ‖Gamma (1 - s)‖ ≤ Real.Gamma (3/4) := by
    simpa only [hr'] using norm_Gamma_bound hs'
  have hsin : ‖sin (Real.pi * s)‖ ≤ Real.exp (Real.pi * |t|) := by
    refine (norm_sin_bound _).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hi, abs_mul,
      abs_of_pos Real.pi_pos, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (half_le_self (abs_nonneg t)) Real.pi_pos.le
  have hinv : (Gamma s)⁻¹ = Gamma (1 - s) * (sin (Real.pi * s) / Real.pi) := by
    calc
      _ = Gamma (1 - s) * (Gamma s * Gamma (1 - s))⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (Gamma_ne_zero_of_re_pos hs'), one_mul]
      _ = _ := by rw [Gamma_mul_Gamma_one_sub, inv_div]
  change ‖digamma s‖ ≤ _
  rw [digamma_def, logDeriv_apply, div_eq_mul_inv, hinv, norm_mul, norm_mul,
    norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ |D| * (Real.Gamma (3/4) * (Real.exp (Real.pi * |t|) / Real.pi)) := by
      gcongr
    _ = _ := by ring

#check digamma_growth
#print axioms digamma_growth

end HilbertPolya.Spectral.PrimeBands
