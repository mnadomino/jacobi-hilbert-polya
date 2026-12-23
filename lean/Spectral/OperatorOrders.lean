import Spectral.OperatorInvert

/-! Absolute sums for the actual zero orders, paper/quotient.tex (2.1).
The dyadic majorant extends the square case in OperatorCompactD. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Translation.OperatorOrders
open Arithmetic

private theorem dyadic (x : ℝ) (hx : 0 ≤ x) :
    ∃ n : ℕ, 1 + x ≤ (2 : ℝ)^n ∧ (2 : ℝ)^n ≤ 2*(1+x) := by
  have h : ∃ n : ℕ, 1+x < (2 : ℝ)^n := pow_unbounded_of_one_lt _ one_lt_two
  refine ⟨Nat.find h, (Nat.find_spec h).le, ?_⟩
  generalize he : Nat.find h = n
  cases n with
  | zero => rw [pow_zero]; linarith
  | succ n =>
    have hh : ¬ 1+x < (2 : ℝ)^n := Nat.find_min h (by omega : n < Nat.find h)
    rw [pow_succ]
    linarith

private def level (s : XiZeros) : ℕ :=
  (dyadic |s.val.re| (abs_nonneg _)).choose

private theorem level_bounds (s : XiZeros) :
    ‖s.val‖ ≤ (2 : ℝ)^(level s) ∧
    (2 : ℝ)^(level s) ≤ 2*(1+|s.val.re|) := by
  obtain ⟨hl,hu⟩ := (dyadic |s.val.re| (abs_nonneg _)).choose_spec
  unfold level
  constructor
  · linarith [s.val.norm_le_abs_re_add_abs_im, Xi_strip s.val s.property]
  · exact hu

private theorem block_bound {p : ℝ} (hp' : 1 < p) {K C : ℝ} (hK : 2 ≤ K) (hC : 0 ≤ C)
    (counting : ∀ L : ℝ, K ≤ L → ∀ u : Finset XiZeros,
      (∀ s ∈ u, ‖s.val‖ ≤ L) → (∑ s ∈ u, (XiOrder s : ℝ)) ≤ C * L * Real.log (2 + L))
    (u : Finset XiZeros) (n : ℕ) (hu : ∀ s ∈ u, level s = n) :
    (∑ s ∈ u, (XiOrder s : ℝ) / (1+|s.val.re|)^p) ≤
      (2:ℝ)^p*C*K * ((2+K) * ((2/(2:ℝ)^p)^n) + 2*((n : ℝ)*(2/(2:ℝ)^p)^n)) := by
  have hK0 : 0 < K := by linarith
  have hp : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hL : K ≤ K * 2^n := le_mul_of_one_le_right hK0.le hp
  have hbound := counting _ hL u (fun s hs => by
    have h := (level_bounds s).1
    rw [hu s hs] at h
    exact h.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hlog : Real.log (2 + K * 2^n) ≤ 2+K+2*n := by
    calc
      _ ≤ Real.log ((2+K)*2^n) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0<2+K), Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ ≤ ∑ s ∈ u, (XiOrder s : ℝ) * ((2:ℝ)^p / ((2 : ℝ)^p)^n) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [← hu s hs]
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm p,
        Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (level_bounds s).2 (by linarith)
    _ ≤ C * (K * 2^n) * (2+K+2*n) * ((2:ℝ)^p / ((2 : ℝ)^p)^n) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hbound.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) (by positivity)
    _ = _ := by
      rw [div_pow]
      field_simp

theorem summable_re {p : ℝ} (hp : 1 < p) :
    Summable fun s : XiZeros => (XiOrder s : ℝ) / (1+|s.val.re|)^p := by
  classical
  obtain ⟨C,L,hC,hcount⟩ := Xi_count
  let K := max 2 L
  have hK : 2 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := by linarith
  have hr : ‖2/(2:ℝ)^p‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hp
  have hs : Summable (fun n : ℕ => (2:ℝ)^p*C*K * ((2+K) * ((2/(2:ℝ)^p)^n) +
      2*((n : ℝ)*(2/(2:ℝ)^p)^n))) := by
    apply Summable.mul_left
    apply Summable.add
    · exact (summable_geometric_of_norm_lt_one hr).mul_left _
    · simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 2
  refine summable_of_sum_le (c := ∑' n : ℕ, (2:ℝ)^p*C*K * ((2+K) * ((2/(2:ℝ)^p)^n) +
    2*((n : ℝ)*(2/(2:ℝ)^p)^n))) (fun _ => by positivity) ?_
  intro u
  refine le_trans ?_ (hs.sum_le_tsum (u.image level) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (g := level) (t := u.image level)
    (fun _ h => Finset.mem_image_of_mem level h)]
  exact Finset.sum_le_sum fun n _ => block_bound hp hK hC
    (fun R hR => hcount R ((le_max_right _ _).trans hR)) _ n
    fun _ h => (Finset.mem_filter.mp h).2


theorem summable_norm {p : ℝ} (hp : 1 < p) :
    Summable fun s : XiZeros => (XiOrder s : ℝ) / ‖s.val‖^p := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp XiZeros_closed_discrete.1.isOpen_compl
    0 OperatorInvert.zero_off
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_re hp).mul_right ((1/r+1)^p))
  intro s
  have h : r ≤ ‖s.val‖ := by
    by_contra! h
    exact hball (show s.val ∈ Metric.ball (0:ℂ) r by simpa using h) s.property
  have hpos := hr.trans_le h
  have hb : 1 + |s.val.re| ≤ (1/r+1)*‖s.val‖ := by
    rw [add_mul, one_mul, one_div, ← div_eq_inv_mul]
    exact add_le_add ((one_le_div hr).mpr h) (Complex.abs_re_le_norm _)
  have hc := Real.rpow_le_rpow (by positivity) hb (show 0 ≤ p by linarith)
  rw [Real.mul_rpow (by positivity) hpos.le] at hc
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem summable_inverse_square :
    Summable fun s : XiZeros => (XiOrder s : ℝ) / ‖s.val‖^2 := by
  simpa using summable_norm (p := 2) (by norm_num)

#check summable_re
#print axioms summable_re
#check summable_norm
#print axioms summable_norm
#check summable_inverse_square
#print axioms summable_inverse_square
end HilbertPolya.Spectral.Translation.OperatorOrders
