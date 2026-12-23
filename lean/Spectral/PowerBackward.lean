import Spectral.PowerData

/-! Backward prime powers and joint summation in the Gaussian trace. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Powers

theorem backward_le {q J p : ℕ} {T y : ℝ} (hp : p.Prime) (hf : 0 ≤ factor q J T y)
    (back : ∀ x : ℝ, 0 ≤ x → |kernel q J T (-x-y)| ≤ factor q J T y * Real.exp (-3*x))
    (n : ℕ) : |backward q J T y p n| ≤ factor q J T y * major T p * ratio^n := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hl2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2
  let x := ((n : ℝ) + 1) * Real.log p
  have hx : 0 ≤ x := by unfold x; positivity
  -- The first three powers of p pay for the logarithm and the square tail.
  have hdecay : (p : ℝ) * Real.exp (-3*x) ≤ 1 / (p : ℝ)^2 * ratio^n := by
    calc
      _ = Real.exp (Real.log p + -3*x) := by rw [Real.exp_add, Real.exp_log hp0]
      _ ≤ Real.exp (-(2 * Real.log p) + (n : ℝ) * (-(Real.log 2)/2)) := by
        apply Real.exp_le_exp.mpr
        unfold x
        have hn : (0 : ℝ) ≤ n := by positivity
        linarith [mul_le_mul_of_nonneg_left hl2 hn, mul_nonneg hn hl]
      _ = _ := by
        rw [Real.exp_add, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hp0,
          Real.exp_nat_mul, one_div, pow_two, ratio]
  have hmajor : 1 / (p : ℝ)^2 ≤ major T p := by
    unfold major
    apply le_add_of_nonneg_left
    split <;> positivity
  rw [backward, abs_mul, abs_of_nonneg hl, neg_mul]
  calc
    _ ≤ (p : ℝ) * (factor q J T y * Real.exp (-3*x)) :=
      mul_le_mul (Real.log_le_self hp0.le) (back x hx) (abs_nonneg _) hp0.le
    _ = factor q J T y * ((p : ℝ) * Real.exp (-3*x)) := mul_left_comm _ _ _
    _ ≤ factor q J T y * (major T p * ratio^n) :=
      mul_le_mul_of_nonneg_left
        (hdecay.trans (mul_le_mul_of_nonneg_right hmajor (pow_nonneg ratio_pos.le n))) hf
    _ = _ := (mul_assoc _ _ _).symm

theorem joint_bound {T C : ℝ} (hs : Summable (major T)) (f : ℕ × ℕ → ℝ)
    (hb : ∀ p n, |f (p,n)| ≤ C * major T p * ratio^n) :
    Summable f ∧ |∑' z, f z| ≤ C * (∑' p, major T p) * (1-ratio)⁻¹ := by
  have hg := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  have hc := hs.mul_left C
  have hprod := summable_mul_of_summable_norm hc.norm hg.norm
  have hnorm : ∀ z : ℕ × ℕ, ‖f z‖ ≤ C * major T z.1 * ratio^z.2 := by
    intro z
    rw [Real.norm_eq_abs]
    exact hb z.1 z.2
  have hsum : Summable f := hprod.of_norm_bounded hnorm
  refine ⟨hsum, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans
    ((hsum.norm.tsum_le_tsum hnorm hprod).trans_eq ?_)
  rw [← hc.tsum_mul_tsum hg hprod, tsum_mul_left, tsum_geometric_of_lt_one ratio_pos.le ratio_lt]

#check backward_le
#check joint_bound
#print axioms backward_le
#print axioms joint_bound
end HilbertPolya.Spectral.PrimeBands.Powers
