import Spectral.PrimeError
import Spectral.PrimeFactorial
import Spectral.PrimeChebyshev

/-! Weighted Mangoldt estimates at inclusive real cutoffs. -/

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.PrimeBands.PrimeWeighted

open Finset ArithmeticFunction
open _root_.HilbertPolya.Spectral.PrimeBands.Dilation
open scoped ArithmeticFunction ArithmeticFunction.zeta

def weighted (x : ℝ) := ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d / (d : ℝ)

private theorem log_sum_floor {x : ℝ} (hx : 0 ≤ x) :
    (∑ d ∈ Ioc 0 ⌊x⌋₊, Real.log (d : ℝ)) =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / (d : ℝ)⌋₊ : ℝ) := by
  have hz (y : ℝ) : T (ζ : ArithmeticFunction ℝ) (fun _ => 1) y = ⌊y⌋₊ := by
    calc
      _ = ∑ _ ∈ Ioc 0 ⌊y⌋₊, (1 : ℝ) := by
        apply sum_congr rfl
        intro d hd
        simp [natCoe_apply, zeta_apply, (mem_Ioc.mp hd).1.ne']
      _ = _ := by simp
  calc
    _ = T log (fun _ => 1) x := by simp [T, log_apply]
    _ = T Λ (T ζ (fun _ => 1)) x := by rw [← convolution _ _ _ hx, vonMangoldt_mul_zeta]
    _ = _ := by simp only [← hz, T]

private theorem floor_error {x : ℝ} (hx : 0 ≤ x) :
    |x * weighted x - ∑ d ∈ Ioc 0 ⌊x⌋₊, Real.log (d : ℝ)| ≤ psi x := by
  rw [weighted, log_sum_floor hx, mul_sum, ← sum_sub_distrib, psi]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  rw [show x * (Λ d / d) - Λ d * (⌊x / (d : ℝ)⌋₊ : ℝ) =
    Λ d * (x / d - (⌊x / (d : ℝ)⌋₊ : ℝ)) by ring]
  rw [abs_mul, abs_of_nonneg hΛ, abs_of_nonneg
    (sub_nonneg.mpr (Nat.floor_le (div_nonneg hx hd₀.le)))]
  exact mul_le_of_le_one_right hΛ (by linarith [Nat.lt_floor_add_one (x / (d : ℝ))])

theorem weighted_error {x : ℝ} (hx : 1 ≤ x) : |weighted x - Real.log x| ≤ 8 := by
  let B := ∑ d ∈ Ioc 0 ⌊x⌋₊, Real.log (d : ℝ)
  have hx₀ : 0 < x := by linarith
  have hB : |B - x * Real.log x + x| ≤ 1 + Real.log x := PrimeFactorial.abs_sum_log_sub hx
  have hlog := Real.log_le_sub_one_of_pos hx₀
  have hcenter : |B - x * Real.log x| ≤ 2*x := by
    have h := abs_sub (B - x * Real.log x + x) x
    rw [add_sub_cancel_right, abs_of_nonneg hx₀.le] at h
    linarith
  have hfloor : |x * weighted x - B| ≤ 6*x :=
    (floor_error hx₀.le).trans (PrimeChebyshev.psi_le_six hx)
  have h : x * |weighted x - Real.log x| ≤ x * 8 := by
    rw [← abs_of_nonneg hx₀.le, ← abs_mul]
    rw [abs_of_nonneg hx₀.le, show x * (weighted x - Real.log x) =
      (x * weighted x - B) + (B - x * Real.log x) by ring]
    have hh := abs_add_le (x * weighted x - B) (B - x * Real.log x)
    linarith
  exact (mul_le_mul_iff_right₀ hx₀).mp h

#check weighted
#check weighted_error
#print axioms weighted
#print axioms weighted_error

end HilbertPolya.Spectral.PrimeBands.PrimeWeighted
