import Spectral.PrimeBands

/-! The two pole contributions to the Gaussian expansion in detection §6.1. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Filter Set

theorem pole_estimate {q : ℕ} (hq : q.Prime) (J : ℕ) (d D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc d D,
      |(gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ (Complex.I/2)).re| ≤
        C * Real.exp ((-1/2 + bandVariance J/8)*T) := by
  have hP : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  have ha : detectionAlpha (Complex.I/2) = -1 := by
    rw [detectionAlpha, ← mul_div_assoc, Complex.I_mul_I]
    norm_num
  have hκ : deficitKappa J ≤ 1 := by
    unfold deficitKappa
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) J]
  have hr : gaussianRate (bandVariance J) (-1) ≤ -1/2 + bandVariance J/8 := by
    norm_num [gaussianRate, bandVariance]
    nlinarith [kappa_pos J]
  refine ⟨Real.log q * Real.exp (-d), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  intro δ hδ
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_gaussianTerm, ha, Nat.cast_one, one_mul, mul_assoc (Real.log q),
    ← Real.exp_add]
  refine mul_le_mul (norm_periodMultiplier_le hP (by simp)) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le hP
  rw [Complex.neg_re, Complex.one_re]
  linarith only [hδ.1, mul_le_mul_of_nonneg_left hr hT]

theorem main_pole (q J : ℕ) (T δ : ℝ) :
    (gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ (-Complex.I/2)).re =
      Real.log q := by
  have ha : detectionAlpha (-Complex.I/2) = 0 := by
    rw [detectionAlpha, ← mul_div_assoc, mul_neg, Complex.I_mul_I]
    norm_num
  simp only [gaussianTerm, ha, Nat.cast_one, periodMultiplier_zero, one_mul,
    sq, mul_zero, add_zero, Complex.exp_zero, mul_one, Complex.ofReal_re]

#check pole_estimate
#check main_pole
#print axioms pole_estimate
#print axioms main_pole
end HilbertPolya.Spectral.PrimeBands
