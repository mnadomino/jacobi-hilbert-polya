import Spectral.PrimeCells

/-! Detection §6.1. Bound the full mass before selecting translated cells. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands

private theorem harmonic_bound (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ)⁻¹) ≤ 1 + Real.log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hs : 0 < (n : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn' hs)
    have he : (n : ℝ) / (n + 1) = 1 - ((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    rw [Real.log_div hn'.ne' hs.ne', he] at hlog
    linarith

/-- The absolute prime weights cost at most the logarithmic bound times
the harmonic sum through the upper endpoint. -/
theorem prime_mass {q J l : ℕ} (hq : q.Prime) :
    (∑ p ∈ primes q J l, |weight p|) ≤
      (2 * bandTime q J l) * (1 + 2 * bandTime q J l) := by
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq.pos
  have hb : 1 ≤ (q : ℝ)^l := one_le_pow₀ hq1
  have hm : 1 ≤ bandM q J l := one_le_pow₀ hb
  have hT : Real.log (upper q J l) ≤ 2 * bandTime q J l := by
    have hq' := zero_lt_one.trans_le hq1
    have hm' := zero_lt_one.trans_le hm
    rw [upper_eq, bandTime, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Real.log_nonneg hq1),
      Real.log_nonneg hm]
  have hT0 : 0 ≤ 2 * bandTime q J l := by
    apply mul_nonneg (by norm_num)
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) (one_le_pow₀ hb))
  calc
    _ ≤ ∑ p ∈ primes q J l, (2 * bandTime q J l) * (p : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp', _, hu⟩ := mem_primes.mp hp
      have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp'.pos
      have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
      have hs : (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ := by
        rw [sq]
        exact mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ h1)
      have hl := Real.log_nonneg h1
      have hle := (Real.log_le_log (zero_lt_one.trans_le h1) (by exact_mod_cast hu)).trans hT
      rw [weight, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs) hl), mul_comm]
      exact mul_le_mul hle (sub_le_self _ (sq_nonneg _)) (sub_nonneg.mpr hs) hT0
    _ = (2 * bandTime q J l) * ∑ p ∈ primes q J l, (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hT0
      refine le_trans ?_ ((harmonic_bound (upper q J l)).trans (add_le_add_right hT 1))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)

#check prime_mass
#print axioms prime_mass
end HilbertPolya.Spectral.PrimeBands
