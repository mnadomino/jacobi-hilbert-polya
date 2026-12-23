import Spectral.FullNormal

/-! Detection §6.1. Absolute convergence of the smoothed prime sum at every
positive time, independently of the explicit formula. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open Filter Set

private theorem shape_bound {v P T u y L : ℝ} (hv : 0 < v) (hP : 0 < P) (hy : y ≤ L) :
    shape v (Real.log P - T + u - y) ≤
      Real.exp (2 * (v + T - u + L)) * (1 / P ^ 2) := by
  let z := Real.log P - T + u - y
  have hs : -(z ^ 2) / (2 * v) + 2 * z ≤ 2 * v := by
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (z - 2 * v)]
  rw [shape, one_div, ← Real.exp_log (pow_pos hP 2), ← Real.exp_neg,
    ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
  push_cast
  dsimp only [z] at hs
  linarith only [hs, hy]

theorem summable_term {q J : ℕ} (hq : q.Prime) {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Summable (term q J T u) := by
  let v := bandVariance J * T
  let L := Real.log q
  let B := Real.exp (2 * (v + T - u + L)) / scale v
  have hv : 0 < v := mul_pos (bandVariance_pos J) hT
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hq.pos)
  have hs : 0 ≤ scale v := Real.sqrt_nonneg _
  have hB : 0 ≤ B := div_nonneg (Real.exp_pos _).le hs
  have hsum := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)
  refine Summable.of_norm_bounded (hsum.mul_left (B * L)) fun p => ?_
  rw [Real.norm_eq_abs, term]
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one hp)).trans ?_
    have hb : ∀ y ∈ uIoc (0 : ℝ) L,
        ‖shape v (Real.log p - T + u - y) / scale v‖ ≤ B * (1 / (p : ℝ)^2) := by
      rw [uIoc_of_le hL]
      intro y hy
      have hn : 0 ≤ shape v (Real.log p - T + u - y) := (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn hs)]
      unfold B
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (shape_bound hv (by exact_mod_cast hp.pos) hy.2) hs
    rw [mul_right_comm B L]
    change |∫ y in (0 : ℝ)..L, shape v (Real.log p - T + u - y) / scale v| ≤ _
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hL] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  · rw [ite_eq_right hp, abs_zero]
    positivity

/-- Only the error inequality remains to be supplied for the expansion field. -/
theorem expansion_of_bound {q J : ℕ} (hq : q.Prime) {Z : Set ℂ} {m : ℂ → ℕ}
    (bound : ∀ d D : ℝ, d ≤ D → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc d D,
      |smooth q J T (-δ) - (Real.log q -
        (∑' t : Z, gaussianTerm m (bandVariance J) (Real.log q) T δ t).re)| ≤
        C * (1 + T)^2 * Real.exp ((-1 / 2 + bandVariance J / 8) * T)) :
    ∀ d D : ℝ, d ≤ D → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc d D,
      Summable (term q J T (-δ)) ∧
      |smooth q J T (-δ) - (Real.log q -
        (∑' t : Z, gaussianTerm m (bandVariance J) (Real.log q) T δ t).re)| ≤
        C * (1 + T)^2 * Real.exp ((-1 / 2 + bandVariance J / 8) * T) := by
  intro d D hd
  obtain ⟨C, hC, he⟩ := bound d D hd
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop 0, he] with T hT h
  exact fun δ hδ => ⟨summable_term hq hT (-δ), h δ hδ⟩

#check summable_term
#print axioms summable_term
#check expansion_of_bound
#print axioms expansion_of_bound
end HilbertPolya.Spectral.PrimeBands.Normal
