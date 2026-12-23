import Spectral.PowerData

/-! Forward proper powers and the coefficient correction in the Gaussian
measurement of primes in trace.tex. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Powers

variable {q J p : ℕ} {T y : ℝ}

private theorem weighted_kernel_le (hp : p.Prime) (hf : 0 ≤ factor q J T y)
    (near : ∀ x : ℝ, |kernel q J T (x-y)| ≤ factor q J T y * Real.exp (x/2))
    (far : ∀ x : ℝ, 4*T ≤ x →
      |kernel q J T (x-y)| ≤ factor q J T y * Real.exp (x/2 - 2*x))
    {x : ℝ} (hx : Real.log p ≤ x) :
    Real.log p / p * (Real.exp (-(x/2)) * |kernel q J T (x-y)|) ≤
      factor q J T y * major T p := by
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have hw : 0 ≤ Real.log p / p := div_nonneg hl hpos.le
  unfold major
  split
  · have h := mul_le_mul_of_nonneg_left (near x) (Real.exp_pos (-(x/2))).le
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    apply (mul_le_mul_of_nonneg_left h hw).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hf
  · rename_i hcut
    have h := mul_le_mul_of_nonneg_left (far x ((le_of_not_ge hcut).trans hx))
      (Real.exp_pos (-(x/2))).le
    rw [mul_left_comm, ← Real.exp_add] at h
    have hw1 : Real.log p / p ≤ 1 := (div_le_one hpos).mpr (Real.log_le_self hpos.le)
    refine (mul_le_of_le_one_left (by positivity) hw1).trans (h.trans ?_)
    rw [zero_add]
    apply mul_le_mul_of_nonneg_left _ hf
    rw [one_div, ← Real.exp_log (pow_pos hpos 2), ← Real.exp_neg, Real.exp_le_exp,
      Real.log_pow]
    push_cast
    linarith

theorem forward_le (hp : p.Prime) (hf : 0 ≤ factor q J T y)
    (near : ∀ x : ℝ, |kernel q J T (x-y)| ≤ factor q J T y * Real.exp (x/2))
    (far : ∀ x : ℝ, 4*T ≤ x →
      |kernel q J T (x-y)| ≤ factor q J T y * Real.exp (x/2 - 2*x))
    (n : ℕ) :
    |forward q J T y p n| ≤ factor q J T y * major T p * ratio^n := by
  have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) := by linarith
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  let x := ((n : ℝ) + 2) * Real.log p
  have hx : Real.log p ≤ x :=
    le_mul_of_one_le_left hl (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hr : Real.exp (-(Real.log p)/2) ≤ ratio := by
    rw [ratio, Real.exp_le_exp]
    linarith only [Real.log_le_log (by norm_num) htwo]
  have he : Real.exp (-((n : ℝ)+2)*Real.log p) =
      (p : ℝ)⁻¹ * Real.exp (-(x/2)) * Real.exp (-(Real.log p)/2)^n := by
    rw [← Real.exp_nat_mul, ← Real.exp_log hpos, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, Real.log_exp]
    unfold x
    congr 1
    ring
  rw [forward, abs_mul, abs_of_nonneg (mul_nonneg hl (Real.exp_pos _).le), he]
  apply le_trans _ (mul_le_mul (weighted_kernel_le hp hf near far hx)
    (pow_le_pow_left₀ (Real.exp_pos _).le hr n) (by positivity)
    (mul_nonneg hf (major_nonneg T p)))
  unfold x
  exact le_of_eq (by ring)

theorem correction_le (hp : p.Prime) (hf : 0 ≤ factor q J T y)
    (near : ∀ x : ℝ, |kernel q J T (x-y)| ≤ factor q J T y * Real.exp (x/2))
    (far : ∀ x : ℝ, 4*T ≤ x →
      |kernel q J T (x-y)| ≤ factor q J T y * Real.exp (x/2 - 2*x)) :
    |correction q J T y p| ≤ factor q J T y * major T p := by
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.pos)
  have he : (p : ℝ)⁻¹ ≤ Real.exp (-(Real.log p/2)) := by
    rw [← Real.exp_log hpos, ← Real.exp_neg, Real.log_exp, Real.exp_le_exp]
    linarith
  rw [correction, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log p / (p : ℝ)^2)]
  apply le_trans _ (weighted_kernel_le hp hf near far le_rfl)
  rw [← mul_assoc (Real.log p / p)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ Real.log p / p))
  exact le_of_eq (by ring)

#check forward_le
#print axioms forward_le
#check correction_le
#print axioms correction_le

end HilbertPolya.Spectral.PrimeBands.Powers
