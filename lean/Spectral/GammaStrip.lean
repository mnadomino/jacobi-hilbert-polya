import Spectral.GammaLine
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Uniform growth of the gamma multiplier during the shift from 2 to 1/2.
The exponential estimate is for use with Gaussian decay. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Complex Metric
open scoped Real

private theorem gamma_right : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  refine (differentiableAt_Gamma z ?_).differentiableWithinAt
  intro m he
  rw [he, neg_re, natCast_re] at hz
  exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz

theorem gamma_diff {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ gammaLine w := by
  have hs : 0 < (w / 2).re := by rw [div_ofNat_re]; exact half_pos hw
  have ho : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hg := gamma_right.analyticAt (ho.mem_nhds hs)
  have hd : DifferentiableAt ℂ digamma (w / 2) :=
    hg.deriv.differentiableAt.div hg.differentiableAt (Gamma_ne_zero_of_re_pos hs)
  exact ((hd.comp w (show DifferentiableAt ℂ (fun z : ℂ => z / 2) w by fun_prop)).sub
    (differentiableAt_const (Real.log π : ℂ))).div_const 2

private theorem gamma_uniform : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ,
    z.re ∈ Set.Icc (1/8 : ℝ) 2 → ‖Gamma z‖ ≤ B := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (1/8 : ℝ) 2) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono
      (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|B|, abs_nonneg _, fun z hz => ?_⟩
  have h : 0 < z.re := lt_of_lt_of_le (by norm_num) hz.1
  refine le_trans ?_ ((le_abs_self (Real.Gamma z.re)).trans
    ((hB z.re hz).trans (le_abs_self B)))
  rw [Gamma_eq_integral h, GammaIntegral, Real.Gamma_eq_integral h]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp hx), sub_re, one_re,
    norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/- Cauchy's derivative formula on a circle of radius 1/8 stays in the larger strip. -/
private theorem gamma_deriv_bound {B : ℝ}
    (hB : ∀ z : ℂ, z.re ∈ Set.Icc (1/8 : ℝ) 2 → ‖Gamma z‖ ≤ B)
    {s : ℂ} (hs : s.re ∈ Set.Icc (1/4 : ℝ) 1) : ‖deriv Gamma s‖ ≤ 8 * B := by
  have hstrip (z : ℂ) (hz : z ∈ closedBall s (1/8)) :
      z.re ∈ Set.Icc (1/8 : ℝ) 2 := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have h := (abs_re_le_norm (z - s)).trans hz
    rw [sub_re, abs_le] at h
    constructor <;> linarith [hs.1, hs.2]
  have hd : DifferentiableOn ℂ Gamma (closedBall s (1/8)) :=
    gamma_right.mono fun z hz => lt_of_lt_of_le (by norm_num) (hstrip z hz).1
  have hp (z : ℂ) (hz : z ∈ sphere s (1/8)) :
      ‖(1 / (z - s)^2) • Gamma z‖ ≤ 64 * B := by
    rw [norm_smul, norm_div, norm_pow, norm_one, mem_sphere_iff_norm.mp hz]
    norm_num
    linarith [hB z (hstrip z (sphere_subset_closedBall hz))]
  have hr : (0 : ℝ) < 1/8 := by norm_num
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hp
  rw [hd.deriv_eq_smul_circleIntegral hr, inv_smul_smul₀ (by simp)] at h
  linarith

private theorem sin_pi_bound (s : ℂ) : ‖sin (π * s)‖ ≤ Real.exp (π * |s.im|) := by
  have h : |((π : ℂ) * s).im| = π * |s.im| := by
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos Real.pi_pos]
  rw [← h, sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_two]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp, norm_exp, mul_I_re, mul_I_re, neg_im, neg_neg, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr (le_abs_self _))
    (Real.exp_le_exp.mpr (neg_le_abs _))

/- At large height the recurrence moves the reflected argument away from Re = 0.
The division by 1 - s costs at most one. -/
private theorem reciprocal_high {B : ℝ}
    (hB : ∀ z : ℂ, z.re ∈ Set.Icc (1/8 : ℝ) 2 → ‖Gamma z‖ ≤ B)
    {s : ℂ} (hs : s.re ∈ Set.Icc (1/4 : ℝ) 1) (hi : 1 ≤ |s.im|) :
    ‖(Gamma s)⁻¹‖ ≤ B / π * Real.exp (π * |s.im|) := by
  have hn : 1 ≤ ‖1 - s‖ := by
    refine le_trans ?_ (abs_im_le_norm (1 - s))
    simpa only [sub_im, one_im, zero_sub, abs_neg] using hi
  have hz : 1 - s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hn)
  have hmem : (1 - s + 1).re ∈ Set.Icc (1/8 : ℝ) 2 := by
    rw [add_re, sub_re, one_re]
    constructor <;> linarith [hs.1, hs.2]
  have hne : Gamma (1 - s) ≠ 0 := by
    have hp := Gamma_ne_zero_of_re_pos (lt_of_lt_of_le (by norm_num) hmem.1)
    rw [Gamma_add_one _ hz] at hp
    exact right_ne_zero_of_mul hp
  have hg : ‖Gamma (1 - s)‖ ≤ B := by
    have h := hB _ hmem
    rw [Gamma_add_one _ hz, norm_mul] at h
    exact (le_mul_of_one_le_left (norm_nonneg _) hn).trans h
  have he : (Gamma s)⁻¹ = Gamma (1 - s) * (sin (π * s) / π) := by
    calc
      _ = Gamma (1 - s) * (Gamma s * Gamma (1 - s))⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      _ = _ := by rw [Gamma_mul_Gamma_one_sub, inv_div]
  rw [he, norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ B * (Real.exp (π * |s.im|) / π) :=
      mul_le_mul hg (div_le_div_of_nonneg_right (sin_pi_bound s) Real.pi_pos.le)
        (by positivity) ((norm_nonneg _).trans hg)
    _ = _ := by ring

theorem gamma_strip : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, a ∈ Set.Icc (1/2 : ℝ) 2 →
    ∀ t : ℝ, ‖gammaLine (vertical a t)‖ ≤ C * Real.exp (π * |t|) := by
  obtain ⟨B, hB, hG⟩ := gamma_uniform
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    differentiable_one_div_Gamma.continuous.continuousOn
  let D := |M| + B / π
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨(8 * B * D + |Real.log π|) / 2, by positivity, fun a ha t => ?_⟩
  let s := vertical a t / 2
  have hr : s.re = a / 2 := by simp [s, vertical, div_ofNat_re, mul_re]
  have hi : |s.im| = |t| / 2 := by
    simp [s, vertical, div_ofNat_im, mul_im, abs_div]
  have hs : s.re ∈ Set.Icc (1/4 : ℝ) 1 := by
    rw [hr]
    constructor <;> linarith [ha.1, ha.2]
  have hexp : 1 ≤ Real.exp (π * |t|) := Real.one_le_exp (by positivity)
  have hinv : ‖(Gamma s)⁻¹‖ ≤ D * Real.exp (π * |t|) := by
    by_cases ht : 2 ≤ |t|
    · refine (reciprocal_high hG hs (by rw [hi]; linarith)).trans ?_
      have h : B / π ≤ D := le_add_of_nonneg_left (abs_nonneg M)
      exact mul_le_mul h (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by rw [hi]; exact half_le_self (abs_nonneg t)) Real.pi_pos.le))
        (Real.exp_pos _).le hD
    · have hmem : s ∈ closedBall (0 : ℂ) 2 := by
        rw [mem_closedBall, dist_zero_right]
        refine (norm_le_abs_re_add_abs_im _).trans ?_
        rw [abs_of_nonneg (show 0 ≤ s.re by linarith [hs.1]), hi]
        linarith [hs.2]
      refine (hM s hmem).trans ((le_abs_self M).trans ?_)
      exact (le_add_of_nonneg_right (show 0 ≤ B / π by positivity)).trans
        (le_mul_of_one_le_right hD hexp)
  have hpsi : ‖digamma s‖ ≤ 8 * B * (D * Real.exp (π * |t|)) := by
    rw [digamma_def, logDeriv_apply, div_eq_mul_inv, norm_mul]
    exact mul_le_mul (gamma_deriv_bound hG hs) hinv (norm_nonneg _) (by positivity)
  change ‖(digamma s - (Real.log π : ℂ)) / 2‖ ≤ _
  rw [norm_div, Complex.norm_two, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_real, Real.norm_eq_abs, add_mul, mul_assoc (8 * B)]
  exact add_le_add hpsi (le_mul_of_one_le_right (abs_nonneg _) hexp)

#check gamma_diff
#print axioms gamma_diff
#check gamma_strip
#print axioms gamma_strip
end HilbertPolya.Spectral.PrimeBands
