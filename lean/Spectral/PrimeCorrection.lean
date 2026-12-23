import Spectral.PrimeError
import Spectral.PrimeFactorial
import Spectral.PrimeHarmonic
import Spectral.PrimeChebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The explicit first-order residual bound at inclusive real cutoffs. -/

set_option autoImplicit false

namespace HilbertPolya.Spectral.PrimeBands.PrimeCorrection

open Finset ArithmeticFunction
open _root_.HilbertPolya.Spectral.PrimeBands.Dilation
open scoped ArithmeticFunction ArithmeticFunction.Moebius

local notation "cγ" => (1 + Real.eulerMascheroniConstant)

theorem correction_bound {x : ℝ} (hx : 1 ≤ x) :
    |correction cγ x| ≤ 5 + Real.log x := by
  let B := ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log (n : ℝ)
  let H := ∑ n ∈ Ioc 0 ⌊x⌋₊, (n : ℝ)⁻¹
  have h₁ : |B - x * Real.log x + x| ≤ 1 + Real.log x := PrimeFactorial.abs_sum_log_sub hx
  have h₂ : x * |H - Real.log x - Real.eulerMascheroniConstant| ≤ 2 :=
    PrimeHarmonic.centered_mul hx
  have hc := PrimeHarmonic.correction_constant_bounds
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfr : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have h₃ : |cγ * ((⌊x⌋₊ : ℝ) - x)| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith [hc.1] : 0 ≤ cγ),
      abs_of_nonpos (sub_nonpos.mpr hfl)]
    have h := mul_le_mul_of_nonneg_left (show -((⌊x⌋₊ : ℝ) - x) ≤ 1 by linarith)
      (show 0 ≤ cγ by linarith [hc.1])
    linarith [hc.2]
  rw [correction_eq]
  change |B - x * H + cγ * (⌊x⌋₊ : ℝ)| ≤ _
  rw [show B - x * H + cγ * (⌊x⌋₊ : ℝ) =
      (B - x * Real.log x + x) - x * (H - Real.log x - Real.eulerMascheroniConstant) +
        cγ * ((⌊x⌋₊ : ℝ) - x) by ring]
  refine (abs_add_le ..).trans ?_
  have h := abs_sub (B - x * Real.log x + x) (x * (H - Real.log x - Real.eulerMascheroniConstant))
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)] at h
  linarith

theorem constant_term_bound {x : ℝ} (hx : 1 ≤ x) :
    |cγ * (Real.log x + psi x)| ≤ 14*x := by
  have hc := PrimeHarmonic.correction_constant_bounds
  have hp : 0 ≤ psi x := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hl := Real.log_nonneg hx
  have hb := PrimeChebyshev.psi_le_six hx
  have hxlog := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
  rw [abs_of_nonneg (mul_nonneg (by linarith [hc.1]) (add_nonneg hl hp))]
  calc
    _ ≤ 2 * (Real.log x + psi x) := mul_le_mul_of_nonneg_right hc.2 (add_nonneg hl hp)
    _ ≤ 14*x := by linarith

private theorem log_correction_sqrt {x : ℝ} (hx : 1 ≤ x) :
    |D (correction cγ) x| ≤ 80 * Real.sqrt x := by
  have hx₀ : 0 < x := by linarith
  have hs := Real.sqrt_pos.2 hx₀
  have ht := Real.sqrt_pos.2 hs
  have hlog := Real.log_nonneg hx
  have hquarter : 1 + Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    have h := Real.log_le_sub_one_of_pos ht
    rw [Real.log_sqrt hs.le, Real.log_sqrt hx₀.le] at h
    linarith
  rw [D, abs_mul, abs_of_nonneg hlog]
  calc
    _ ≤ Real.log x * (5 + Real.log x) := mul_le_mul_of_nonneg_left (correction_bound hx) hlog
    _ ≤ 5 * (1 + Real.log x)^2 := by nlinarith
    _ ≤ 5 * (4 * Real.sqrt (Real.sqrt x))^2 := by gcongr
    _ = 80 * Real.sqrt x := by nlinarith [Real.sq_sqrt hs.le]

private theorem inv_sqrt_sum_le (n : ℕ) :
    (∑ d ∈ Ioc 0 n, (Real.sqrt (d : ℝ))⁻¹) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
      ext d
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hs, sum_insert (by simp), Nat.cast_succ]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.2 (by linarith)
    have step : (Real.sqrt ((n : ℝ)+1))⁻¹ ≤
        2 * (Real.sqrt ((n : ℝ)+1) - Real.sqrt n) := by
      rw [← one_div, div_le_iff₀ hp]
      nlinarith only [Real.sq_sqrt hn, Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by linarith),
        sq_nonneg (Real.sqrt ((n : ℝ)+1) - Real.sqrt n)]
    linarith

theorem dilated_log_bound {x : ℝ} (hx : 1 ≤ x) :
    |T μ (D (correction cγ)) x| ≤ 160*x := by
  have hx₀ : 0 ≤ x := by linarith
  have hsum : (∑ d ∈ Ioc 0 ⌊x⌋₊, (Real.sqrt (d : ℝ))⁻¹) ≤ 2 * Real.sqrt x := by
    exact (inv_sqrt_sum_le _).trans (by gcongr; exact Nat.floor_le hx₀)
  unfold T
  calc
    _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, |((μ : ArithmeticFunction ℝ) d) * D (correction cγ) (x/d)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, (80 * Real.sqrt x) * (Real.sqrt (d : ℝ))⁻¹ := by
      apply sum_le_sum
      intro d hd
      have hd' := mem_Ioc.mp hd
      have hp : 0 < (d : ℝ) := by exact_mod_cast hd'.1
      have harg : 1 ≤ x / d := (one_le_div hp).2 ((Nat.le_floor_iff hx₀).1 hd'.2)
      have hμ : |(μ : ArithmeticFunction ℝ) d| ≤ 1 := by
        rw [intCoe_apply]
        exact_mod_cast (abs_moebius_le_one (n := d))
      rw [abs_mul]
      calc
        _ ≤ |D (correction cγ) (x/d)| := mul_le_of_le_one_left (abs_nonneg _) hμ
        _ ≤ 80 * Real.sqrt (x/d) := log_correction_sqrt harg
        _ = _ := by rw [Real.sqrt_div hx₀, div_eq_mul_inv, mul_assoc]
    _ ≤ (80 * Real.sqrt x) * (2 * Real.sqrt x) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 160*x := by nlinarith [Real.sq_sqrt hx₀]

theorem residual_bound {x : ℝ} (hx : 1 ≤ x) : |residual x| ≤ 174*x := by
  rw [cancellation cγ hx]
  exact (abs_sub _ _).trans ((add_le_add (dilated_log_bound hx) (constant_term_bound hx)).trans
    (by ring_nf; rfl))

#check correction_bound
#check constant_term_bound
#check dilated_log_bound
#check residual_bound
#print axioms correction_bound
#print axioms constant_term_bound
#print axioms dilated_log_bound
#print axioms residual_bound

end HilbertPolya.Spectral.PrimeBands.PrimeCorrection
