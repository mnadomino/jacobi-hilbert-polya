import Spectral.PrimeBands

/-! S §4, first comparison (paper/arithmetic.md §3). Bound the two costs
uniformly in the endpoint count, before choosing the intervals. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Filter

variable {q J l : ℕ} {R C k : ℝ}

private theorem endpoint_cost_count (hb : 1 ≤ (q : ℝ)^l)
    (hk : k ≤ 2 * (cellCount q J l : ℝ) * upper q J l + 1 + 4 * l * Real.log q) :
    k ≤ (2 * (q : ℝ) + 5) * (bandM q J l ^ 5 * ((q : ℝ)^l)^102) := by
  let b := (q : ℝ)^l
  let m := bandM q J l
  have hm : 1 ≤ m := one_le_pow₀ hb
  have hmain : 2 * (cellCount q J l : ℝ) * upper q J l =
      2 * q * (m ^ 5 * b ^ 102) := by
    unfold cellCount upper
    push_cast
    change 2 * (q * m ^ 3) * (m ^ 2 * b ^ 102) = _
    ring
  have hsize : b ≤ m ^ 5 * b ^ 102 := calc
    b = b ^ 1 := (pow_one _).symm
    _ ≤ b ^ 102 := pow_le_pow_right₀ hb (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm)
  have hlog : Real.log b ≤ b := Real.log_le_self (zero_le_one.trans hb)
  rw [hmain, mul_assoc 4, ← Real.log_pow] at hk
  change k ≤ (2 * q + 5) * (m ^ 5 * b ^ 102)
  linarith only [hk, hb, hlog, hsize]

private theorem scale_cost_bound (hb : 1 ≤ (q : ℝ)^l) (hJ : 190 ≤ J)
    (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hk : k ≤ 2 * (cellCount q J l : ℝ) * upper q J l + 1 + 4 * l * Real.log q) :
    C * Real.log (bandM q J l) / ((q : ℝ)^l)^87 +
        R * k * ((q : ℝ)^l)^2 / bandM q J l ^ 6 ≤
      (C * J + R * (2 * q + 5)) / ((q : ℝ)^l)^86 := by
  let b := (q : ℝ)^l
  let m := bandM q J l
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hm : 0 < m := pow_pos hb' J
  have hpow : b ^ 190 ≤ m := pow_le_pow_right₀ hb hJ
  rw [add_div]
  apply add_le_add
  · change C * Real.log (b ^ J) / b ^ 87 ≤ C * J / b ^ 86
    rw [Real.log_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C * (J * b) * b ^ 86 := by
        gcongr
        exact Real.log_le_self hb'.le
      _ = _ := by ring
  · change R * k * b ^ 2 / m ^ 6 ≤ R * (2 * q + 5) / b ^ 86
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ R * ((2 * q + 5) * (m ^ 5 * b ^ 102)) * b ^ 2 * b ^ 86 := by
        gcongr
        exact endpoint_cost_count hb hk
      _ = R * (2 * q + 5) * (m ^ 5 * b ^ 190) := by ring
      _ ≤ R * (2 * q + 5) * (m ^ 5 * m) := by gcongr
      _ = _ := by rw [pow_succ m 5]

/-- At a fixed prime and precision the tail depends only on the two fixed
cost coefficients and the scale parameters, uniformly in the count. -/
theorem scale_cost {q J : ℕ} (hq : q.Prime) (hJ : 100000 ≤ J)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) :
    ∀ᶠ l : ℕ in atTop, ∀ k : ℝ,
      k ≤ 2 * (cellCount q J l : ℝ) * upper q J l + 1 + 4 * l * Real.log q →
      C * Real.log (bandM q J l) / ((q : ℝ)^l)^87 +
        R * k * ((q : ℝ)^l)^2 / bandM q J l ^ 6 ≤ 1 / 2 := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq'
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * (C * J + R * (2 * q + 5))))]
    with l hl
  intro k hk
  have hb : 1 ≤ (q : ℝ)^l := one_le_pow₀ hq'.le
  refine (scale_cost_bound hb (by omega : 190 ≤ J) hR hC hk).trans ?_
  have hle : (q : ℝ)^l ≤ ((q : ℝ)^l)^86 := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (by decide : 1 ≤ 86)
  have hp : 0 < ((q : ℝ)^l)^86 := zero_lt_one.trans_le (hb.trans hle)
  rw [div_le_div_iff₀ hp (by norm_num), one_mul, mul_comm _ (2 : ℝ)]
  exact hl.trans hle

#check scale_cost
#print axioms scale_cost
end HilbertPolya.Spectral.PrimeBands
