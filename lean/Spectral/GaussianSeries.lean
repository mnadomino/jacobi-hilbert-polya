import Spectral.Refinement

/-! Detection §6.1. Real Taylor sums for both integrals of the unnormalized
Gaussian, with oriented endpoints. No rounding of the inputs is involved. -/

set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open MeasureTheory Filter Set
open scoped Topology

private def partialExp (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-x)^k / (k.factorial : ℝ)

private theorem error_step (n : ℕ) (x : ℝ) :
    Real.exp (-x) - partialExp (n+1) x =
      -(∫ t in (0:ℝ)..x, Real.exp (-t) - partialExp n t) := by
  have he : IntervalIntegrable (fun t => Real.exp (-t)) volume 0 x :=
    (show Continuous (fun t : ℝ => Real.exp (-t)) by fun_prop).intervalIntegrable _ _
  have hp : IntervalIntegrable (partialExp n) volume 0 x :=
    (show Continuous (partialExp n) by unfold partialExp; fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub he hp, intervalIntegral.integral_comp_neg Real.exp,
    integral_exp, neg_zero, Real.exp_zero]
  unfold partialExp
  rw [Finset.sum_range_succ', intervalIntegral.integral_finsetSum
    (f := fun (k : ℕ) t => (-t)^k / (k.factorial : ℝ)) (by
      intro k _
      exact (show Continuous (fun t : ℝ => (-t)^k / (k.factorial : ℝ)) by
        fun_prop).intervalIntegrable _ _)]
  have h (k : ℕ) : (∫ t in (0:ℝ)..x, (-t)^k / (k.factorial : ℝ)) =
      -((-x)^(k+1) / ((k+1).factorial : ℝ)) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_neg (fun t => t^k),
      integral_pow, neg_zero, zero_pow (Nat.succ_ne_zero _), Nat.factorial_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [h, Finset.sum_neg_distrib, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  ring

/-- Integrate the preceding remainder, starting from exp(-x) ≤ 1.
This needs no restriction on the size of x relative to the order. -/
private theorem error_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - partialExp n x| ≤ x^n / (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero =>
    simpa [partialExp, abs_of_pos (Real.exp_pos _)] using
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  | succ n ih =>
    rw [error_step, abs_neg, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t in (0:ℝ)..x, t^n / (n.factorial : ℝ) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hx
        · exact Eventually.of_forall fun t ht => by
            rw [Real.norm_eq_abs]
            exact ih ht.1.le
        · exact (show Continuous (fun t : ℝ => t^n / (n.factorial : ℝ)) by
            fun_prop).intervalIntegrable _ _
      _ = _ := by
        rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _),
          Nat.factorial_succ]
        push_cast
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

/-- The k-th integrated Taylor term of detection §6.1. -/
def gaussianTerm (v A B : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * (B^(2*k+1) - A^(2*k+1)) /
    ((2*(k : ℝ)+1) * k.factorial * (2*v)^k)

private theorem integral_term (v A B : ℝ) (k : ℕ) :
    (∫ t in A..B, (-(t^2 / (2*v)))^k / (k.factorial : ℝ)) = gaussianTerm v A B k := by
  have eq (t : ℝ) : (-(t^2 / (2*v)))^k / (k.factorial : ℝ) =
      (-1 : ℝ)^k * t^(2*k) / (2*v)^k / k.factorial := by
    rw [← neg_div, ← neg_one_mul (t^2), div_pow, mul_pow, pow_mul]
  simp only [eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, integral_pow, gaussianTerm]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem integral_partialExp (v A B : ℝ) (n : ℕ) :
    (∫ t in A..B, partialExp n (t^2 / (2*v))) =
      ∑ k ∈ Finset.range n, gaussianTerm v A B k := by
  unfold partialExp
  rw [intervalIntegral.integral_finsetSum
    (f := fun (k : ℕ) t => (-(t^2 / (2*v)))^k / (k.factorial : ℝ)) (by
      intro k _
      exact (show Continuous (fun t : ℝ => (-(t^2 / (2*v)))^k / (k.factorial : ℝ)) by
        fun_prop).intervalIntegrable _ _)]
  simp only [integral_term]

variable {v A B B₀ c : ℝ}

private theorem integral_bound (hc : 0 < c) (hv : c ≤ 2*v)
    (ha : |A| ≤ B₀) (hb : |B| ≤ B₀) (n : ℕ) (f : ℝ → ℝ)
    (hf : ∀ t, |f t| ≤ (t^2 / (2*v))^n / (n.factorial : ℝ)) :
    |∫ t in A..B, f t| ≤ 2*B₀ * (B₀^2 / c)^n / n.factorial := by
  have hlen : |B-A| ≤ 2*B₀ := by linarith [abs_sub B A]
  have h : ∀ t ∈ uIoc A B, ‖f t‖ ≤ (B₀^2 / c)^n / (n.factorial : ℝ) := by
    intro t ht
    have ht' : |t| ≤ B₀ := abs_le.mpr
      (uIcc_subset_Icc (abs_le.mp ha) (abs_le.mp hb) (uIoc_subset_uIcc ht))
    have hsq : t^2 ≤ B₀^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht' 2
    rw [Real.norm_eq_abs]
    have hv' := hc.trans_le hv
    exact (hf t).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div₀ (sq_nonneg _) hsq hc hv) n)
      (by positivity))
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans ?_
  rw [mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlen (by positivity))
    (by positivity)

/-- Uniform majorant of each exact summand. -/
theorem gaussianTerm_bound (hc : 0 < c) (hv : c ≤ 2*v)
    (ha : |A| ≤ B₀) (hb : |B| ≤ B₀) (k : ℕ) :
    |gaussianTerm v A B k| ≤ 2*B₀ * (B₀^2 / c)^k / k.factorial := by
  rw [← integral_term]
  apply integral_bound hc hv ha hb
  intro t
  have hv' := hc.trans_le hv
  rw [abs_div, abs_pow, abs_neg, abs_of_nonneg (show 0 ≤ t^2 / (2*v) by positivity),
    abs_of_nonneg (by positivity)]

/-- With n retained terms, the error is bounded by the majorant at n.
This also covers the empty sum and either orientation of the interval. -/
theorem gaussianIntegral_error (hc : 0 < c) (hv : c ≤ 2*v)
    (ha : |A| ≤ B₀) (hb : |B| ≤ B₀) (n : ℕ) :
    |(∫ t in A..B, shape v t) - ∑ k ∈ Finset.range n, gaussianTerm v A B k| ≤
      2*B₀ * (B₀^2 / c)^n / n.factorial := by
  have hp : Continuous (fun t : ℝ => partialExp n (t^2 / (2*v))) := by
    unfold partialExp
    fun_prop
  rw [← integral_partialExp, ← intervalIntegral.integral_sub
    ((continuous v).intervalIntegrable _ _) (hp.intervalIntegrable _ _)]
  apply integral_bound hc hv ha hb
  intro t
  have hv' := hc.trans_le hv
  rw [shape, neg_div]
  exact error_le n (by positivity)

/-- The order-d approximation with the symmetric radius in detection §6.1. -/
theorem gaussianIntegral_taylor (hc : 0 < c) (hv : c ≤ 2*v)
    (ha : |A| ≤ B₀) (hb : |B| ≤ B₀) (d : ℕ) :
    |(∫ t in A..B, shape v t) - ∑ k ∈ Finset.range (d+1),
        (-1 : ℝ)^k * (B^(2*k+1) - A^(2*k+1)) /
          ((2*(k : ℝ)+1) * k.factorial * (2*v)^k)| ≤
      2*B₀ * (B₀^2 / c)^(d+1) / (d+1).factorial :=
  gaussianIntegral_error hc hv ha hb (d+1)

theorem gaussianMajorant_summable (B₀ c : ℝ) :
    Summable (fun n : ℕ => 2*B₀ * (B₀^2 / c)^n / n.factorial) := by
  simpa only [mul_div_assoc] using
    (Real.summable_pow_div_factorial (B₀^2 / c)).mul_left (2*B₀)

/-- The radius tends to zero independently of the endpoints and variance
subject to the bounds in `gaussianIntegral_taylor`. -/
theorem gaussianRadius_tendsto (B₀ c : ℝ) :
    Tendsto (fun d : ℕ => 2*B₀ * (B₀^2 / c)^(d+1) / (d+1).factorial)
      atTop (𝓝 0) :=
  (gaussianMajorant_summable B₀ c).tendsto_atTop_zero.comp
    (tendsto_atTop_mono (fun d : ℕ => Nat.le_succ d) tendsto_id)

/-- The absolutely convergent real series has the exact oriented integral as its sum. -/
theorem gaussianIntegral_hasSum (hc : 0 < c) (hv : c ≤ 2*v)
    (ha : |A| ≤ B₀) (hb : |B| ≤ B₀) :
    HasSum (gaussianTerm v A B) (∫ t in A..B, shape v t) := by
  have h := gaussianMajorant_summable B₀ c
  have hs : Summable (fun k => ‖gaussianTerm v A B k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [Real.norm_eq_abs]
      exact gaussianTerm_bound hc hv ha hb k) h
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs, tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto_atTop_zero
    (fun _ => dist_nonneg) (fun n => ?_)
  rw [dist_comm, Real.dist_eq]
  exact gaussianIntegral_error hc hv ha hb n

#check gaussianIntegral_taylor
#check gaussianIntegral_error
#check gaussianTerm_bound
#check gaussianMajorant_summable
#check gaussianRadius_tendsto
#check gaussianIntegral_hasSum
#print axioms gaussianIntegral_taylor
#print axioms gaussianIntegral_error
#print axioms gaussianTerm_bound
#print axioms gaussianMajorant_summable
#print axioms gaussianRadius_tendsto
#print axioms gaussianIntegral_hasSum

end HilbertPolya.Spectral.PrimeBands.Normal
