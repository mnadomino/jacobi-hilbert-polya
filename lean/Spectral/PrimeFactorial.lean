import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary inclusive log-factorial estimates for B02. -/

set_option autoImplicit false

namespace HilbertPolya.Spectral.PrimeBands.PrimeFactorial

open Finset

private theorem log_step {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    1 - y / x ≤ Real.log x - Real.log y ∧
      Real.log x - Real.log y ≤ x / y - 1 := by
  have hp : 0 < x / y := div_pos hx hy
  rw [← Real.log_div hx.ne' hy.ne']
  exact ⟨by simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos hp,
    Real.log_le_sub_one_of_pos hp⟩

private theorem sum_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Ioc 0 (n + 1), f k) = f (n + 1) + ∑ k ∈ Ioc 0 n, f k := by
  rw [show Ioc 0 (n + 1) = insert (n + 1) (Ioc 0 n) by
    ext k
    simp only [mem_Ioc, mem_insert]
    omega, sum_insert (by simp)]

theorem sum_log_eq_log_factorial (n : ℕ) :
    (∑ k ∈ Ioc 0 n, Real.log (k : ℝ)) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

theorem log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n + n ∧
    Real.log (n.factorial : ℝ) - (n : ℝ) * Real.log n + n ≤
      ∑ k ∈ Ioc 0 n, (k : ℝ)⁻¹ := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show Ioc 0 1 = ({1} : Finset ℕ) by decide]
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have hq : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨hl, hu⟩ := log_step hp hq
    have hl' : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      convert hl using 1
      field_simp
      ring
    have hu' : Real.log ((n : ℝ) + 1) - Real.log n ≤ (n : ℝ)⁻¹ := by
      convert hu using 1
      field_simp
      ring
    have lower := mul_le_mul_of_nonneg_left hl' hp.le
    have upper := mul_le_mul_of_nonneg_left hu' hp.le
    have e₁ : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    have e₂ : (n : ℝ) * ((n : ℝ) + 1)⁻¹ = 1 - ((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    rw [e₂] at lower
    rw [e₁] at upper
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      sum_succ, Nat.cast_succ]
    constructor <;> nlinarith only [ih.1, ih.2, lower, upper]

private theorem harmonic_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Ioc 0 n, (k : ℝ)⁻¹) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show Ioc 0 1 = ({1} : Finset ℕ) by decide]
  | succ n hn ih =>
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have hq : 0 < (n : ℝ) + 1 := by positivity
    have hl := (log_step hp hq).1
    have he : 1 - (n : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    rw [he] at hl
    rw [sum_succ, Nat.cast_succ]
    linarith

theorem abs_sum_log_sub {x : ℝ} (hx : 1 ≤ x) :
    |(∑ k ∈ Ioc 0 ⌊x⌋₊, Real.log (k : ℝ)) - x * Real.log x + x| ≤ 1 + Real.log x := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hp : 0 < (n : ℝ) := by linarith
  have hx' : 0 < x := by linarith
  obtain ⟨hl, hu⟩ := log_step hp hx'
  have eql : x * (1 - (n : ℝ) / x) = x - n := by field_simp
  have equ : (n : ℝ) * (x / (n : ℝ) - 1) = x - n := by field_simp
  have lower := mul_le_mul_of_nonneg_left hl hx'.le
  have upper := mul_le_mul_of_nonneg_left hu hp.le
  rw [eql] at lower
  rw [equ] at upper
  have shift₀ : 0 ≤ (x * Real.log x - x) - ((n : ℝ) * Real.log n - n) := by
    have h := mul_nonneg (sub_nonneg.mpr hnx) (Real.log_nonneg hn')
    nlinarith only [h, lower]
  have shift₁ : (x * Real.log x - x) - ((n : ℝ) * Real.log n - n) ≤ Real.log x := by
    have h := mul_nonneg (sub_nonneg.mpr hxn.le) (Real.log_nonneg hx)
    nlinarith only [h, upper]
  change |(∑ k ∈ Ioc 0 n, Real.log (k : ℝ)) - x * Real.log x + x| ≤ _
  rw [sum_log_eq_log_factorial, abs_le]
  have hb := log_factorial_bounds hn
  have hc := (harmonic_le n hn).trans (add_le_add_right (Real.log_le_log hp hnx) 1)
  constructor <;> linarith only [hb.1, hb.2, hc, shift₀, shift₁]

#check sum_log_eq_log_factorial
#check log_factorial_bounds
#check abs_sum_log_sub
#print axioms sum_log_eq_log_factorial
#print axioms log_factorial_bounds
#print axioms abs_sum_log_sub

end HilbertPolya.Spectral.PrimeBands.PrimeFactorial
