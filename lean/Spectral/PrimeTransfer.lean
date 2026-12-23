import Spectral.PrimeConvergence
import Spectral.ThetaLimit
import Spectral.ThetaCorrection
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Removing higher prime powers and closing the fixed-band input. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Real Filter
open scoped Classical

theorem prime_power_error :
    Tendsto (fun x : ℝ => (Dilation.psi x - Chebyshev.theta x) / x) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  have hh : Tendsto (fun x : ℝ => 2 * (log x / √x)) atTop (nhds 0) := by
    simpa only [sqrt_eq_rpow, mul_zero] using h.const_mul 2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hh.eventually (gt_mem_nhds hε)] with x hx he
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ?_ he
  have hp : 0 < x := by linarith
  rw [abs_div, abs_of_pos hp]
  have hb : |Dilation.psi x - Chebyshev.theta x| ≤ 2 * √x * log x :=
    Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
  refine (div_le_div_of_nonneg_right hb hp.le).trans_eq ?_
  have hs := sqrt_pos.mpr hp
  have ht := sq_sqrt hp.le
  calc
    _ = 2 * √x * log x / (√x)^2 := by rw [ht]
    _ = _ := by field_simp

theorem theta_limit : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) := by
  have h := Dilation.psi_limit.sub prime_power_error
  rw [sub_zero] at h
  apply h.congr
  intro x
  simp only [sub_div, sub_sub_cancel]

theorem theta_log_eq (u : ℝ) : thetaLog u = Chebyshev.theta (exp u) := by
  have he (p : ℕ) (hp : p.Prime) : log p ≤ u ↔ p ≤ ⌊exp u⌋₊ := by
    rw [log_le_iff_le_exp (Nat.cast_pos.mpr hp.pos), Nat.le_floor_iff (exp_pos u).le]
  unfold thetaLog Chebyshev.theta
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊exp u⌋₊), Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro p hp
    by_cases h : p.Prime
    · rw [ite_eq_left ⟨h,(he p h).mpr (Finset.mem_Ioc.mp hp).2⟩, ite_eq_left h]
    · simp [h]
  · intro p hp
    apply ite_eq_right
    rintro ⟨h,hlog⟩
    exact hp (Finset.mem_Ioc.mpr ⟨h.pos,(he p h).mp hlog⟩)

theorem theta_log_limit : Tendsto (fun u : ℝ => exp (-u) * thetaLog u) atTop (nhds 1) := by
  apply (theta_limit.comp tendsto_exp_atTop).congr
  intro u
  simp only [Function.comp_apply, theta_log_eq, exp_neg, div_eq_inv_mul]

theorem prime_intervals : IntervalMass :=
  ThetaWindow.intervals (corrected_theta theta_log_limit)

theorem prime_bands : FixedBands := prime_intervals.unions

#check prime_power_error
#check theta_limit
#check theta_log_eq
#check theta_log_limit
#check prime_intervals
#check prime_bands
#print axioms prime_power_error
#print axioms theta_limit
#print axioms theta_log_eq
#print axioms theta_log_limit
#print axioms prime_intervals
#print axioms prime_bands
end HilbertPolya.Spectral.PrimeBands
