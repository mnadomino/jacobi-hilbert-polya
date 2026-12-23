import Spectral.PrimeError
import Spectral.PrimeFactorial
import Mathlib.Data.Nat.Choose.Bounds

/-! Elementary Chebyshev bounds in the normalization of `PrimeError`. -/

set_option autoImplicit false

namespace HilbertPolya.Spectral.PrimeBands.PrimeChebyshev

open Finset ArithmeticFunction _root_.HilbertPolya.Spectral.PrimeBands.Dilation
open scoped ArithmeticFunction ArithmeticFunction.zeta

private theorem zeta_count (x : ℝ) : T (ζ : ArithmeticFunction ℝ) (fun _ => 1) x = ⌊x⌋₊ := by
  calc
    _ = ∑ _ ∈ Ioc 0 ⌊x⌋₊, (1 : ℝ) := by
      apply sum_congr rfl
      intro d hd
      simp [natCoe_apply, zeta_apply, (mem_Ioc.mp hd).1.ne']
    _ = _ := by simp

private theorem log_factorial_floor (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * (⌊(n : ℝ) / d⌋₊ : ℝ) := by
  have h := convolution Λ (ζ : ArithmeticFunction ℝ) (fun _ => 1)
    (x := (n : ℝ)) (Nat.cast_nonneg n)
  rw [vonMangoldt_mul_zeta] at h
  calc
    _ = T log (fun _ => 1) (n : ℝ) := by
      rw [← PrimeFactorial.sum_log_eq_log_factorial]
      simp [T, log_apply]
    _ = T Λ (T ζ (fun _ => 1)) (n : ℝ) := h
    _ = _ := by
      simp only [T, Nat.floor_natCast]
      apply sum_congr rfl
      intro d _
      exact congrArg (Λ d * ·) (zeta_count ((n : ℝ) / d))

private theorem floor_double (x : ℝ) (hx : 0 ≤ x) : 2 * ⌊x⌋₊ ≤ ⌊2*x⌋₊ := by
  apply Nat.le_floor
  push_cast
  linarith [Nat.floor_le hx]

private theorem psi_mono : Monotone psi := by
  intro x y hxy
  apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  exact fun n _ _ => vonMangoldt_nonneg (n := n)

theorem psi_double (n : ℕ) : psi (2 * (n : ℝ)) ≤ psi n + 2 * n := by
  have hpad : psi n = ∑ d ∈ Ioc 0 (n+n), if d ≤ n then Λ d else 0 := by
    rw [← sum_filter]
    unfold psi
    rw [Nat.floor_natCast]
    congr 1
    ext d
    simp only [mem_Ioc, mem_filter]
    omega
  have hsmall : Real.log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 (n+n),
      if d ≤ n then Λ d * (⌊(n : ℝ) / d⌋₊ : ℝ) else 0 := by
    rw [log_factorial_floor, ← sum_filter]
    congr 1
    ext d
    simp only [mem_Ioc, mem_filter]
    omega
  have hdifference : psi (2 * (n : ℝ)) - psi n ≤
      Real.log ((n+n).factorial : ℝ) - 2 * Real.log (n.factorial : ℝ) := by
    rw [show (2 : ℝ) * n = ((n+n : ℕ) : ℝ) by push_cast; ring,
      hpad, log_factorial_floor (n+n), hsmall]
    rw [show psi ((n+n : ℕ) : ℝ) = ∑ d ∈ Ioc 0 (n+n), Λ d by
      simp only [psi, Nat.floor_natCast]]
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro d hd
    have hp : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    by_cases hdn : d ≤ n
    · simp only [hdn, ite_true, sub_self]
      have h := floor_double ((n : ℝ) / d) (by positivity)
      have he : 2 * ((n : ℝ) / d) = ((n+n : ℕ) : ℝ) / d := by push_cast; ring
      rw [he] at h
      have hr : (2 : ℝ) * (⌊(n : ℝ) / d⌋₊ : ℝ) ≤ (⌊((n+n : ℕ) : ℝ) / d⌋₊ : ℝ) := by
        exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_left hr hΛ]
    · simp only [hdn, ite_false, mul_zero, sub_zero]
      have hh : (1 : ℝ) ≤ ((n+n : ℕ) : ℝ) / d :=
        (one_le_div hp).2 (by exact_mod_cast (mem_Ioc.mp hd).2)
      have hf : (1 : ℝ) ≤ (⌊((n+n : ℕ) : ℝ) / d⌋₊ : ℝ) := by
        exact_mod_cast (Nat.le_floor (n := 1) (by simpa using hh))
      exact le_mul_of_one_le_right hΛ hf
  have hbin := congrArg (fun k : ℕ => Real.log (k : ℝ))
    (Nat.add_choose_mul_factorial_mul_factorial n n)
  have hc : 0 < ((n+n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ n+n by omega)
  push_cast at hbin
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' (by positivity)] at hbin
  have hb : ((n+n).choose n : ℝ) ≤ (2 : ℝ)^(n+n) := by
    exact_mod_cast Nat.choose_le_two_pow (n+n) n
  have hlog := Real.log_le_log hc hb
  rw [Real.log_pow] at hlog
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast at hlog
  nlinarith only [hdifference, hbin, hlog, mul_nonneg hn (show 0 ≤ 1 - Real.log 2 by linarith)]

theorem psi_le_six {x : ℝ} (hx : 1 ≤ x) : psi x ≤ 6*x := by
  have hn (n : ℕ) : psi n ≤ 6*n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsmall : n ≤ 1
      · have hz : n = 0 ∨ n = 1 := by omega
        rcases hz with rfl | rfl
        · simp [psi]
        · norm_num [psi, show Ioc 0 1 = ({1} : Finset ℕ) by decide]
      · let m := (n+1)/2
        have hmn : m < n := by dsimp [m]; omega
        have hnm : n ≤ 2*m := by dsimp [m]; omega
        have hcost : 8*m ≤ 6*n := by dsimp [m]; omega
        have hmono := psi_mono (show (n : ℝ) ≤ 2 * m by exact_mod_cast hnm)
        have hi := ih m hmn
        have hb := psi_double m
        have hc : (8 : ℝ)*m ≤ 6*n := by exact_mod_cast hcost
        linarith
  have he : psi x = psi (⌊x⌋₊ : ℕ) := by simp [psi]
  rw [he]
  exact (hn _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))

#check psi_double
#check psi_le_six
#print axioms psi_double
#print axioms psi_le_six

end HilbertPolya.Spectral.PrimeBands.PrimeChebyshev
