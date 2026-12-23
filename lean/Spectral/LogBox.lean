import Spectral.Refinement

/-! Detection §6.1. Rational enclosures for the logarithms in the
prime intervals and the common scale. The width limit is for fixed n. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Refinement
open Filter Topology

def logT (n : ℕ) : ℚ := ((n : ℚ) - 1) / (n + 1)

def logPartial (n d : ℕ) : ℚ :=
  2 * ∑ k ∈ Finset.range d, logT n ^ (2 * k + 1) / (2 * (k : ℚ) + 1)

def logError (n d : ℕ) : ℚ :=
  2 * logT n ^ (2 * d + 1) / ((2 * (d : ℚ) + 1) * (1 - logT n ^ 2))

def logBox (n d : ℕ) : GreedyCost.Box :=
  let s := logPartial n d
  ⟨s, s + logError n d⟩

variable {n : ℕ}

theorem logT_bounds (hn : 0 < n) : 0 ≤ logT n ∧ logT n < 1 := by
  have h : (1 : ℚ) ≤ n := by exact_mod_cast hn
  unfold logT
  exact ⟨div_nonneg (sub_nonneg.mpr h) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem logSeries (hn : 0 < n) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * (logT n : ℝ) ^ (2 * k + 1))
      (Real.log n) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.hasSum_log_one_add (sub_nonneg.mpr h)
  rw [show (n : ℝ) - 1 + 2 = n + 1 by ring, show 1 + ((n : ℝ) - 1) = n by ring] at hs
  unfold logT
  push_cast
  exact hs

/-- Freeze the denominator at the first omitted term and sum the
remaining powers with common ratio t². -/
theorem logBox_valid (hn : 0 < n) (d : ℕ) :
    ((logBox n d).lo : ℝ) ≤ Real.log n ∧ Real.log n ≤ (logBox n d).hi := by
  let t : ℝ := logT n
  have ht : 0 ≤ t := Rat.cast_nonneg.mpr (logT_bounds hn).1
  have ht' : t < 1 := by
    unfold t
    exact_mod_cast (logT_bounds hn).2
  have hs := (hasSum_nat_add_iff' d).mpr (logSeries hn)
  have he : (logPartial n d : ℝ) =
      ∑ k ∈ Finset.range d, 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1) := by
    unfold logPartial
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [t]
    ring
  rw [← he] at hs
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t)
    (pow_lt_one₀ ht ht' (by decide : 2 ≠ 0))).mul_left
      (2 * t ^ (2 * d + 1) / (2 * (d : ℝ) + 1))
  have hu : Real.log n - logPartial n d ≤ (logError n d : ℝ) := by
    unfold logError
    push_cast
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (1 - _)]
    refine hasSum_le (fun k => ?_) hs hg
    change 2 * (1 / (2 * ((k + d : ℕ) : ℝ) + 1)) * t ^ (2 * (k + d) + 1) ≤ _
    rw [show 2 * (k + d) + 1 = (2 * d + 1) + 2 * k by omega, pow_add, pow_mul]
    calc
      _ ≤ 2 * (1 / (2 * (d : ℝ) + 1)) * (t ^ (2 * d + 1) * (t ^ 2) ^ k) := by
        gcongr
        exact Nat.le_add_left _ _
      _ = _ := by ring
  change (logPartial n d : ℝ) ≤ Real.log n ∧ Real.log n ≤ ((logPartial n d + logError n d : ℚ) : ℝ)
  rw [Rat.cast_add, add_comm]
  refine ⟨sub_nonneg.mp (hasSum_le (fun k => ?_) hasSum_zero hs), sub_le_iff_le_add.mp hu⟩
  change (0 : ℝ) ≤ 2 * (1 / (2 * ((k + d : ℕ) : ℝ) + 1)) * t ^ (2 * (k + d) + 1)
  positivity

theorem logBox_width (n d : ℕ) : (logBox n d).hi - (logBox n d).lo = logError n d := by
  simp [logBox]

theorem logBox_width_tendsto_rat (hn : 0 < n) :
    Tendsto (fun d => (logBox n d).hi - (logBox n d).lo) atTop (𝓝 0) := by
  simp only [logBox_width, logError]
  obtain ⟨ht, ht'⟩ := logT_bounds hn
  have hden := sub_pos.mpr (pow_lt_one₀ ht ht' (by decide : 2 ≠ 0))
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht').comp
    (tendsto_atTop_mono (fun d : ℕ => show d ≤ 2 * d + 1 by omega) tendsto_id)
  have hu : Tendsto (fun d : ℕ => 2 * logT n ^ (2 * d + 1) / (1 - logT n ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, zero_div] using
      (hp.const_mul 2).div_const (1 - logT n ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun d => ?_) (fun d => ?_)
  · dsimp only
    positivity
  · exact div_le_div_of_nonneg_left (by positivity) hden
      (le_mul_of_one_le_left hden.le (by simp))

theorem logBox_width_tendsto (hn : 0 < n) :
    Tendsto (fun d => ((logBox n d).hi : ℝ) - (logBox n d).lo) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Rat.cast_sub, Rat.cast_zero] using
    Rat.isEmbedding_coe_real.continuous.continuousAt.tendsto.comp (logBox_width_tendsto_rat hn)

theorem logBox_one (d : ℕ) : logBox 1 d = ⟨0, 0⟩ := by
  simp [logBox, logPartial, logError, logT]

#check logT
#check logPartial
#check logError
#check logBox
#check logT_bounds
#check logBox_valid
#check logBox_width
#check logBox_width_tendsto_rat
#check logBox_width_tendsto
#check logBox_one
#print axioms logT
#print axioms logPartial
#print axioms logError
#print axioms logBox
#print axioms logT_bounds
#print axioms logBox_valid
#print axioms logBox_width
#print axioms logBox_width_tendsto_rat
#print axioms logBox_width_tendsto
#print axioms logBox_one

end HilbertPolya.Spectral.PrimeBands.Refinement
