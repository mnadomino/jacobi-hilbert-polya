import Spectral.PrimeBands

/-! Archimedean bound for the Gaussian specialization in detection §6.1.
The weighted integral of the multiplier is an input. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set

private theorem arch_majorant {q J : ℕ} {T δ d : ℝ} (hq : q.Prime)
    (hv : 1 ≤ bandVariance J * T) (hd : d ≤ δ) (G : ℝ → ℝ) (t : ℝ) :
    ‖G t * (gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ t).re‖ ≤
      |G t| * Real.exp (-(t^2)/2) * (Real.log q * Real.exp (-d/2)) *
        Real.exp ((-1/2 + bandVariance J/8)*T) := by
  have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  have ha : (detectionAlpha t).re = -1/2 := by
    rw [detectionAlpha_re, Complex.ofReal_im]
    ring
  have he : T * gaussianRate (bandVariance J) (detectionAlpha t) +
      δ * (detectionAlpha t).re ≤
      -(t^2)/2 + -d/2 + (-1/2 + bandVariance J/8)*T := by
    rw [gaussianRate, ha, detectionAlpha_im, Complex.ofReal_re]
    linarith only [hd, mul_le_mul_of_nonneg_right hv (sq_nonneg t)]
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg (G t))).trans ?_
  rw [norm_gaussianTerm, Nat.cast_one, one_mul]
  have hm := norm_periodMultiplier_le hp (ha.trans_le (by norm_num))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hm (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hp) (abs_nonneg (G t))).trans_eq ?_
  rw [Real.exp_add, Real.exp_add]
  ring

/-- Uniform for all shifts in the indicated interval. Only the lower endpoint
enters the constant. The absolute weight need not determine a measurable sign. -/
theorem arch_estimate {G : ℝ → ℝ}
    (hg : Integrable (fun t => |G t| * Real.exp (-(t^2)/2)))
    {q : ℕ} (hq : q.Prime) (J : ℕ) (d D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc d D,
      |∫ t : ℝ, G t * (gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ t).re| ≤
        C * Real.exp ((-1/2 + bandVariance J/8)*T) := by
  have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  refine ⟨(∫ t : ℝ, |G t| * Real.exp (-(t^2)/2)) * (Real.log q * Real.exp (-d/2)),
    mul_nonneg (integral_nonneg fun t => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg hp (Real.exp_pos _).le), ?_⟩
  have ht : Tendsto (fun T : ℝ => bandVariance J*T) atTop atTop :=
    tendsto_id.const_mul_atTop (bandVariance_pos J)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with T hv
  intro δ hδ
  rw [← Real.norm_eq_abs, ← integral_mul_const, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((hg.mul_const _).mul_const _)
    (Eventually.of_forall (arch_majorant hq hv hδ.1 G))

/-- For a measurable multiplier the signed integrand is integrable at every
shift once the variance reaches one. -/
theorem arch_integrable {G : ℝ → ℝ}
    (hg : Integrable (fun t => |G t| * Real.exp (-(t^2)/2)))
    (hm : AEStronglyMeasurable G volume) {q J : ℕ} (hq : q.Prime)
    {T : ℝ} (hv : 1 ≤ bandVariance J * T) (δ : ℝ) :
    Integrable (fun t : ℝ =>
      G t * (gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ t).re) := by
  have ha : Continuous (fun t : ℝ => detectionAlpha t) :=
    (continuous_const.mul Complex.continuous_ofReal).sub continuous_const
  have hn : ∀ t : ℝ, detectionAlpha t ≠ 0 := by
    intro t h
    have he := detectionAlpha_re t
    rw [h, Complex.zero_re, Complex.ofReal_im] at he
    norm_num at he
  have hp : Continuous (fun t : ℝ => periodMultiplier (Real.log q) (detectionAlpha t)) := by
    simp_rw [periodMultiplier_eq (hn _) (Real.log q)]
    exact (((continuous_const.mul ha).cexp).sub continuous_const).div ha hn
  have hc : Continuous (fun t : ℝ =>
      (gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ t).re) := by
    unfold gaussianTerm
    exact Complex.continuous_re.comp ((continuous_const.mul hp).mul
      ((continuous_const.mul (ha.add (continuous_const.mul (ha.pow 2)))).add
        (continuous_const.mul ha)).cexp)
  exact ((hg.mul_const _).mul_const _).mono' (hm.mul hc.aestronglyMeasurable)
    (Eventually.of_forall (arch_majorant hq hv (le_refl δ) G))

#check arch_integrable
#print axioms arch_integrable
#check arch_estimate
#print axioms arch_estimate
end HilbertPolya.Spectral.PrimeBands
