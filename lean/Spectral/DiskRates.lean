import Spectral.DiskData

/-! The finite divisor count and the logarithmic cost of the disk estimate. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology

private theorem disk_log_sq {K d : ℝ} (hK : 0 < K) (hd : 0 < d) :
    ∀ᶠ R : ℝ in atTop, K * R * Real.log (6 * R) ^ 2 ≤ d * R ^ 2 := by
  have ht : Tendsto (fun R : ℝ => 6 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).def
    (show 0 < d / (6 * K) by positivity)
  filter_upwards [eventually_gt_atTop 0, ht.eventually h] with R hR hl
  simp only [Real.rpow_two, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ 6 * R by positivity)] at hl
  calc
    _ ≤ K * R * (d / (6 * K) * (6 * R)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = d * R ^ 2 := by field_simp

/-- For each fixed positive Gaussian rate, the Harnack exponent eventually
costs at most half the quadratic decay. All orders in the disk are counted. -/
theorem disk_rates (C b : ℝ) (hC : 0 ≤ C) (hb : 0 < b) :
    ∀ᶠ R : ℝ in atTop, massR R ≤ R^2 ∧
      5 * (C * (2*R) * Real.log (2 + 2*R) + Real.log 3 +
        (Real.log 2 + massR R * Real.log (5*R))) ≤ b/2 * R^2 := by
  obtain ⟨A, L, hA, count⟩ := Xi_count
  have ht : Tendsto (fun R : ℝ => 6 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop L,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    disk_log_sq (show 0 < 4 * A + 1 by positivity) zero_lt_one,
    disk_log_sq (show 0 < 5 * (2 * C + 2 + 4 * A) by positivity) (half_pos hb)]
    with R hR hL hl hmass hcost
  let t := Real.log (6 * R)
  change 1 ≤ t at hl
  have hR0 : 0 < R := by linarith
  have ht0 : 0 ≤ t := zero_le_one.trans hl
  have hsq : t ≤ t ^ 2 := by rw [sq]; exact le_mul_of_one_le_right ht0 hl
  have hc : t ≤ R * t ^ 2 := hsq.trans (le_mul_of_one_le_left (sq_nonneg _) hR)
  have hn : massR R ≤ A * (4 * R) * t := by
    refine (count (4 * R) (by linarith) (roots R) (fun z hz => (mem_roots z R).mp hz)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
      (by positivity)
  constructor
  · rw [one_mul] at hmass
    calc
      _ ≤ A * (4 * R) * t := hn
      _ ≤ A * (4 * R) * t ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (4 * A + 1) * R * t ^ 2 := by
        linarith only [mul_nonneg hR0.le (sq_nonneg t)]
      _ ≤ R ^ 2 := hmass
  · have hB : Real.log (2 + 2 * R) ≤ t ^ 2 :=
      (Real.log_le_log (by positivity) (show 2 + 2 * R ≤ 6 * R by linarith)).trans hsq
    have h3 : Real.log 3 ≤ R * t ^ 2 :=
      (Real.log_le_log (by norm_num) (show 3 ≤ 6 * R by linarith)).trans hc
    have h2 : Real.log 2 ≤ R * t ^ 2 :=
      (Real.log_le_log (by norm_num) (show 2 ≤ 6 * R by linarith)).trans hc
    have hp : massR R * Real.log (5 * R) ≤ A * (4 * R) * t * t :=
      mul_le_mul hn (Real.log_le_log (by positivity) (by linarith))
        (Real.log_nonneg (by linarith)) (by positivity)
    refine le_trans ?_ hcost
    change _ ≤ 5 * (2 * C + 2 + 4 * A) * R * t ^ 2
    linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ C * (2 * R) by positivity),
      h3, h2, hp]

#check disk_rates
#print axioms disk_rates
end HilbertPolya.Spectral.PrimeBands
