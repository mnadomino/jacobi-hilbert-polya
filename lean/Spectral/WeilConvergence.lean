import Spectral.GammaWeight
import Spectral.WindowTransform

/-! Absolute convergence of the complex spectral and gamma terms for
all positive times. No trace identity is needed here. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory

variable {q J : ℕ} {T : ℝ} {Z : Set ℂ} {m : ℂ → ℕ}

theorem spectral_summable (strip : ∀ z ∈ Z, |z.im| ≤ 1/2)
    (count : RadialOrderBound Z m) (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    Summable (fun z : Z => gaussianTerm m (bandVariance J) (Real.log q) T δ z) := by
  have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  have hv := mul_pos (bandVariance_pos J) hT
  refine Summable.of_norm_bounded
    ((count.summable_gaussianWeight hv strip).mul_right
      (Real.log q * Real.exp (1+|δ|))) ?_
  intro z
  let a := detectionAlpha z
  have ha : -1 ≤ a.re ∧ a.re ≤ 0 := by
    unfold a
    rw [detectionAlpha_re]
    obtain ⟨l,u⟩ := abs_le.mp (strip z z.property)
    constructor <;> linarith
  have he : δ*a.re ≤ |δ| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨ha.1,ha.2.trans zero_le_one⟩)
  have hr : T * gaussianRate (bandVariance J) a + δ * a.re ≤
      gaussianRate (bandVariance J*T) a + (1+|δ|) := by
    unfold gaussianRate
    linarith only [ha.1, he, mul_nonpos_of_nonneg_of_nonpos hT.le ha.2]
  rw [norm_gaussianTerm,gaussianWeight]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (norm_periodMultiplier_le hp ha.2)
    (Nat.cast_nonneg (m z))) (Real.exp_le_exp.mpr hr) (Real.exp_pos _).le
    (mul_nonneg (Nat.cast_nonneg _) hp)).trans_eq ?_
  rw [Real.exp_add]
  unfold a
  ring

theorem gamma_integral (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    Integrable (fun t : ℝ => (gammaWeight t : ℂ) *
      gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ t) := by
  have hv := half_pos (mul_pos (bandVariance_pos J) hT)
  have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  have ha : Continuous (fun t : ℝ => detectionAlpha t) :=
    (continuous_const.mul Complex.continuous_ofReal).sub continuous_const
  have hn : ∀ t : ℝ, detectionAlpha t ≠ 0 := by
    intro t h
    have he := detectionAlpha_re t
    rw [h,Complex.zero_re,Complex.ofReal_im] at he
    norm_num at he
  have hm : Continuous (fun t : ℝ => periodMultiplier (Real.log q) (detectionAlpha t)) := by
    simp_rw [periodMultiplier_eq (hn _) (Real.log q)]
    exact (((continuous_const.mul ha).cexp).sub continuous_const).div ha hn
  refine ((weight_of_growth digamma_growth hv).mul_const
    (Real.log q * Real.exp ((-1/2 + bandVariance J/8)*T - δ/2))).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have := gammaWeight_continuous
    simp only [gaussianTerm, Nat.cast_one,one_mul]
    fun_prop
  filter_upwards with t
  have hr : (detectionAlpha t).re = -1/2 := by
    rw [detectionAlpha_re,Complex.ofReal_im]
    ring
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_gaussianTerm,Nat.cast_one,one_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (norm_periodMultiplier_le hp (hr.trans_le (by norm_num))) (Real.exp_pos _).le)
    (abs_nonneg (gammaWeight t))).trans_eq ?_
  rw [gaussianRate,hr,detectionAlpha_im,Complex.ofReal_re]
  rw [show T * (-1/2 + bandVariance J / 2 * ((-1/2)^2 - t^2)) + δ * (-1 / 2) =
      -(bandVariance J*T/2)*t^2 + ((-1/2+bandVariance J/8)*T-δ/2) by ring,
      Real.exp_add]
  ring

#print axioms spectral_summable
#print axioms gamma_integral
end HilbertPolya.Spectral.PrimeBands
