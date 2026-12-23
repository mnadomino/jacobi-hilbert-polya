import Spectral.PowerData

/-! Gaussian measurement of primes in trace.tex. Sum the common majorant
over all natural numbers, including the zero term. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Powers

-- Local version of the private harmonic estimate in Spectral.PrimeMass.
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

theorem major_sum {T : ℝ} (hT : 0 ≤ T) :
    Summable (major T) ∧ (∑' p, major T p) ≤
      (16 + ∑' p : ℕ, (1 / (p : ℝ)^2)) * (1 + T)^2 := by
  let N := ⌊Real.exp (4 * T)⌋₊
  let f (p : ℕ) := if Real.log p ≤ 4 * T then Real.log p / p else 0
  have hs : ∀ p ∉ Finset.range (N + 1), f p = 0 := by
    intro p hp
    have hNp : N < p := Nat.lt_of_succ_le (Nat.le_of_not_lt (mt Finset.mem_range.mpr hp))
    have hp' : 0 < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hNp
    exact ite_eq_right fun h => hNp.not_ge (Nat.le_floor ((Real.log_le_iff_le_exp hp').mp h))
  have hi := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)
  have hsum : HasSum (major T) ((∑ p ∈ Finset.range (N + 1), f p) +
      ∑' p : ℕ, (1 / (p : ℝ)^2)) :=
    (hasSum_sum_of_ne_finset_zero hs).add hi.hasSum
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, add_mul]
  apply add_le_add
  · have hN : 1 ≤ N := Nat.le_floor (by simpa using Real.one_le_exp (show 0 ≤ 4 * T by positivity))
    have hlog : Real.log N ≤ 4 * T :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (Real.exp_pos _).le)
    calc
      _ ≤ ∑ p ∈ Finset.range (N + 1), 4 * T * (p : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun p _ => ?_
        unfold f
        split
        next h =>
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right h (by positivity)
        next => positivity
      _ = 4 * T * ∑ p ∈ Finset.range (N + 1), (p : ℝ)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 4 * T * (1 + 4 * T) := mul_le_mul_of_nonneg_left
        ((harmonic_bound N).trans (add_le_add_right hlog 1)) (by positivity)
      _ ≤ _ := by linarith only [hT]
  · exact le_mul_of_one_le_right (tsum_nonneg fun _ => by positivity)
      (one_le_pow₀ (by linarith))

#check major_sum
#print axioms major_sum
end HilbertPolya.Spectral.PrimeBands.Powers
