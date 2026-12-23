import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Centered harmonic bounds for real cutoffs in B02. -/

set_option autoImplicit false

namespace HilbertPolya.Spectral.PrimeBands.PrimeHarmonic

open Finset

theorem sum_inv_eq_harmonic (n : ℕ) :
    (∑ k ∈ Ioc 0 n, (k : ℝ)⁻¹) = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Ioc 0 (n + 1) = insert (n + 1) (Ioc 0 n) := by
      ext k
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hs, sum_insert (by simp), ih, harmonic_succ]
    push_cast
    exact add_comm _ _

theorem centered {x : ℝ} (hx : 1 ≤ x) :
    |(∑ k ∈ Ioc 0 ⌊x⌋₊, (k : ℝ)⁻¹) - Real.log x - Real.eulerMascheroniConstant| ≤
      ((⌊x⌋₊ : ℕ) : ℝ)⁻¹ := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn₀ : n ≠ 0 := by omega
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [Real.eulerMascheroniSeq] at hl
  simp only [Real.eulerMascheroniSeq', hn₀, ite_false] at hu
  have hlog₀ := Real.log_le_log hp hnx
  have hlog₁ := Real.log_le_log (by linarith : 0 < x) hxn.le
  have hstep : Real.log ((n : ℝ) + 1) - Real.log n ≤ (n : ℝ)⁻¹ := by
    rw [← Real.log_div (by linarith : (n : ℝ) + 1 ≠ 0) hp.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith) hp :
      0 < ((n : ℝ) + 1) / n)
    have he : ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ := by
      field_simp
      linarith
    exact h.trans_eq he
  change |(∑ k ∈ Ioc 0 n, (k : ℝ)⁻¹) - Real.log x - Real.eulerMascheroniConstant| ≤ _
  rw [sum_inv_eq_harmonic, abs_le]
  constructor <;> linarith only [hl, hu, hlog₀, hlog₁, hstep]

theorem inv_floor_le {x : ℝ} (hx : 1 ≤ x) : ((⌊x⌋₊ : ℕ) : ℝ)⁻¹ ≤ 2 / x := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hn' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [← one_div]
  apply (div_le_div_iff₀ (by linarith) (by linarith : 0 < x)).2
  linarith

theorem centered_mul {x : ℝ} (hx : 1 ≤ x) :
    x * |(∑ k ∈ Ioc 0 ⌊x⌋₊, (k : ℝ)⁻¹) - Real.log x - Real.eulerMascheroniConstant| ≤ 2 := by
  have hx' : 0 < x := by linarith
  calc
    _ ≤ x * (2 / x) := mul_le_mul_of_nonneg_left ((centered hx).trans (inv_floor_le hx)) hx'.le
    _ = 2 := by field_simp

theorem correction_constant_bounds :
    1 ≤ 1 + Real.eulerMascheroniConstant ∧ 1 + Real.eulerMascheroniConstant ≤ 2 := by
  have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 0
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1
  rw [Real.eulerMascheroniSeq_zero] at hl
  rw [Real.eulerMascheroniSeq'_one] at hu
  constructor <;> linarith

#check sum_inv_eq_harmonic
#check centered
#check inv_floor_le
#check centered_mul
#check correction_constant_bounds
#print axioms sum_inv_eq_harmonic
#print axioms centered
#print axioms inv_floor_le
#print axioms centered_mul
#print axioms correction_constant_bounds

end HilbertPolya.Spectral.PrimeBands.PrimeHarmonic
