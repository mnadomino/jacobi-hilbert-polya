import Spectral.PrimeShift
import Spectral.PrimeWeighted

/-! Inclusive symmetry formula and absolute majorant at real cutoffs. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset ArithmeticFunction PrimeWeighted PrimeCorrection
open scoped ArithmeticFunction

variable {x : ℝ}

theorem sum_bound (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, selbergCoeff n) - 2*x*Real.log x| ≤ 188*x := by
  have hp : 0 < x := by linarith
  have hid : T Λ id x = x * weighted x := by
    rw [weighted, mul_sum]
    apply sum_congr rfl
    intro n _
    simp only [id_eq]
    ring
  have hr := abs_le.mp (residual_bound hx)
  have hs := log_shift hx
  have hw := abs_le.mp (weighted_error hx)
  have hlo := mul_le_mul_of_nonneg_left hw.1 hp.le
  have hhi := mul_le_mul_of_nonneg_left hw.2 hp.le
  rw [sum_identity hp, hid]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem remainder_bound (hx : 1 ≤ x) :
    |D residual x - T Λ residual x| / x ≤ 1400 * (1 + Real.log x) := by
  have hp : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have ht : |T Λ residual x| ≤ 174*x*weighted x := by
    rw [weighted, mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun n hn => ?_)
    have h := mem_Ioc.mp hn
    have harg : 1 ≤ x/n :=
      (one_le_div (Nat.cast_pos.mpr h.1)).mpr ((Nat.le_floor_iff hp.le).mp h.2)
    rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
    exact (mul_le_mul_of_nonneg_left (residual_bound harg) vonMangoldt_nonneg).trans_eq
      (by ring)
  have hd : |D residual x| ≤ Real.log x * (174*x) := by
    rw [D, abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (residual_bound hx) hl
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp (weighted_error hx)).2 hp.le
  rw [div_le_iff₀ hp]
  refine (abs_sub _ _).trans ?_
  linarith [mul_nonneg hp.le hl]

theorem normalized (hx : 1 ≤ x) :
    (Real.log x)^2 * |error x / x| ≤
      (∑ n ∈ Ioc 0 ⌊x⌋₊, selbergCoeff n / n * |error (x/n) / (x/n)|) +
        1400 * (1 + Real.log x) := by
  have hp : 0 < x := by linarith
  have he : T selbergCoeff (fun y => |error y|) x / x =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, selbergCoeff n / n * |error (x/n) / (x/n)| := by
    rw [T, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Ioc.mp hn).1
    rw [abs_div, abs_of_pos (div_pos hp hn')]
    field_simp
  have h := div_le_div_of_nonneg_right (majorant hp) hp.le
  rw [add_div, he, mul_div_assoc] at h
  rw [abs_div, abs_of_pos hp]
  exact h.trans (add_le_add le_rfl (remainder_bound hx))

#check sum_bound
#check remainder_bound
#check normalized
#print axioms sum_bound
#print axioms remainder_bound
#print axioms normalized
end HilbertPolya.Spectral.PrimeBands.Dilation
