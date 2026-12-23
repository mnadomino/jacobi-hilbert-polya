import Spectral.XiOrders

/-! Real even endpoints for the strip comparison. Bound the Dirichlet series
in its half-plane of absolute convergence and remove both poles together. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic
open Complex Filter

/-- The term at zero vanishes. Starting at 2, majorize each term by
`1 / (k - 1) - 1 / k`, keeping the last reciprocal in the induction. -/
private theorem endpoint_sum (p : ℕ) (hp : 1 < p) :
    ‖∑' k : ℕ, 1 / (k : ℂ) ^ p‖ ≤ 2 := by
  have hs := Real.summable_one_div_nat_pow.mpr hp
  have hn : ∀ k : ℕ, ‖1 / (k : ℂ) ^ p‖ = 1 / (k : ℝ) ^ p := by
    intro k
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  refine (norm_tsum_le_tsum_norm (by simp_rw [hn]; exact hs)).trans ?_
  simp_rw [hn]
  have hsum (m : ℕ) :
      ∑ k ∈ Finset.range (m + 2), 1 / (k : ℝ) ^ p ≤ 2 - 1 / ((m : ℝ) + 1) := by
    induction m with
    | zero => norm_num [Finset.sum_range_succ, zero_pow (show p ≠ 0 by omega)]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have hm : 1 ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpow : ((m : ℝ) + 1) * (m + 2) ≤ ((m : ℝ) + 2) ^ p :=
        le_trans (by nlinarith) (pow_le_pow_right₀ hm hp)
      have ht := one_div_le_one_div_of_le (by positivity) hpow
      have he : 1 / (((m : ℝ) + 1) * (m + 2)) = 1 / ((m : ℝ) + 1) - 1 / (m + 2) := by
        field_simp
        ring
      rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
      linarith
  refine le_of_tendsto (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)) ?_
  exact Eventually.of_forall fun m ↦ (hsum m).trans (sub_le_self _ (by positivity))

private theorem endpoint_completed (n : ℕ) (hn : 1 ≤ n) :
    ‖completedRiemannZeta (2 * (n : ℂ))‖ ≤ (n.factorial : ℝ) := by
  have hπ : 2 ≤ Real.pi ^ n := by
    have h := pow_le_pow_right₀ (show 1 ≤ Real.pi by linarith [Real.two_le_pi]) hn
    rw [pow_one] at h
    exact Real.two_le_pi.trans h
  have hg : ‖Gamma (n : ℂ)‖ ≤ (n.factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.cast_succ, Gamma_nat_eq_factorial, Complex.norm_natCast]
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have hs : 1 < (2 * (n : ℂ)).re := by
    simp
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hz : ‖∑' k : ℕ, 1 / (k : ℂ) ^ (2 * (n : ℂ))‖ ≤ 2 := by
    rw [show 2 * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl]
    simp_rw [cpow_natCast]
    exact endpoint_sum (2 * n) (by omega)
  rw [completedZeta_eq_tsum_of_one_lt_re hs, neg_div, mul_div_cancel_left₀ _ two_ne_zero,
    cpow_neg, cpow_natCast, norm_mul, norm_mul, norm_inv, norm_pow,
    Complex.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ (Real.pi ^ n)⁻¹ * (n.factorial : ℝ) * Real.pi ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) (hz.trans hπ)
        (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- Keep the cancellation between the two pole terms even at the first endpoint. -/
private theorem endpoint_poles (s : ℂ) (hs : 2 ≤ ‖s‖) :
    ‖completedRiemannZeta₀ s‖ ≤ ‖completedRiemannZeta s‖ + 1 / 2 := by
  have h₀ : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have h₁ : 1 ≤ ‖s - 1‖ := by
    have h := norm_sub_norm_le s 1
    rw [norm_one] at h
    linarith
  have he : completedRiemannZeta₀ s = completedRiemannZeta s - 1 / (s * (s - 1)) := by
    have h : s - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [completedRiemannZeta_eq, ← neg_sub s 1]
    field_simp
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_div, norm_one, norm_mul]
  apply one_div_le_one_div_of_le (by norm_num)
  simpa using mul_le_mul hs h₁ (by norm_num) (norm_nonneg s)

/-- Factorial growth at every positive even integer for the entire completion. -/
theorem even_bound (n : ℕ) (hn : 1 ≤ n) :
    ‖completedRiemannZeta₀ (2 * (n : ℂ))‖ ≤ (n.factorial : ℝ) + 1 / 2 := by
  have hs : 2 ≤ ‖2 * (n : ℂ)‖ := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  exact (endpoint_poles _ hs).trans (add_le_add (endpoint_completed n hn) le_rfl)

theorem endpoint_two_lt : ‖completedRiemannZeta₀ 2‖ < 2 := by
  have h := even_bound 1 le_rfl
  norm_num at h
  linarith

#check even_bound
#print axioms even_bound
#check endpoint_two_lt
#print axioms endpoint_two_lt

end HilbertPolya.Spectral.Arithmetic
