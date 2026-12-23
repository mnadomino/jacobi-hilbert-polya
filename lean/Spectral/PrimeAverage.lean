import Spectral.PrimePrefix
import Spectral.PrimeAbel

/-! Uniform error for the dilation comparison with zero extension below one. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset ArithmeticFunction
open scoped ArithmeticFunction

def ratio (x : ℝ) := if 1 ≤ x then error x / x else 0
def mean (x : ℝ) (k : ℕ) :=
  ∑ d ∈ Ioc 0 ⌊x⌋₊, selbergCoeff d / d * |ratio (x / (k * d : ℕ))|

variable {x : ℝ} {k : ℕ}

theorem scale_mean (hx : 1 ≤ x) (hk : 0 < k) :
    x * mean x k = k * ∑ i ∈ Ioc 0 ⌊x⌋₊, partialA (i/k) * (samples x i - samples x (i+1)) := by
  have hp : 0 < x := by linarith
  have hs : samples x (⌊x⌋₊+1) = 0 := by simp [samples]
  unfold partialA
  rw [← abel_mul (fun n => selbergCoeff n) _ hk hs, mean, mul_sum, mul_sum]
  have hh (d : ℕ) (hd : 0 < d) :
      1 ≤ x / (k*d : ℕ) ↔ d ≤ ⌊x⌋₊/k := by
    rw [one_le_div (Nat.cast_pos.mpr (Nat.mul_pos hk hd)), ← Nat.le_floor_iff hp.le,
      Nat.le_div_iff_mul_le hk, Nat.mul_comm d k]
  symm
  calc
    _ = ∑ d ∈ Ioc 0 (⌊x⌋₊/k), x * (selbergCoeff d / d * |ratio (x / (k*d : ℕ))|) := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hd
      have hd' := (hh d hl).mpr hu
      have hc : k*d ≤ ⌊x⌋₊ := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk).mp hu
      rw [samples, ite_eq_left hc, ratio, ite_eq_left hd', abs_div,
        abs_of_pos (show 0 < x / (k*d : ℕ) by linarith), Nat.cast_mul]
      have h₁ := Nat.cast_pos (α := ℝ) |>.mpr hk
      have h₂ := Nat.cast_pos (α := ℝ) |>.mpr hl
      field_simp
    _ = _ := by
      refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self _ _)) ?_
      intro d hd hn
      have hl := (mem_Ioc.mp hd).1
      have h : ¬ 1 ≤ x / (k*d : ℕ) := fun h => hn (mem_Ioc.mpr ⟨hl,(hh d hl).mp h⟩)
      rw [ratio, ite_eq_right h, abs_zero, mul_zero, mul_zero]

theorem mean_shift (hx : 1 ≤ x) (hk : 0 < k) :
    |mean x 1 - mean x k| ≤ 7 * (376 + 2 * Real.log k) * (1 + Real.log x) := by
  have hp : 0 < x := by linarith
  let C := 376 + 2 * Real.log k
  have hc : 0 ≤ C := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
    dsimp [C]
    linarith
  have hb := abel_mul (fun _ => 1) (budget x) (N := ⌊x⌋₊) (k := 1) (by decide)
    (by simp [budget])
  simp only [Nat.div_one, one_mul, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul,
    mul_one] at hb
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, scale_mean hx (by decide),
    scale_mean hx hk, Nat.cast_one, one_mul, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Ioc 0 ⌊x⌋₊, C * (i * (budget x i - budget x (i+1))) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
      rw [Nat.div_one, ← mul_assoc, ← sub_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul (prefix_bound hk (mem_Ioc.mp hi).1) (variation hx hi)
        (abs_nonneg _) (mul_nonneg hc (Nat.cast_nonneg _))
    _ ≤ C * (7*x*(1+Real.log x)) := by
      rw [← mul_sum, ← hb]
      exact mul_le_mul_of_nonneg_left (budget_sum hx) hc
    _ = _ := by unfold C; ring

theorem shifted_majorant (hx : 1 ≤ x) (hk : 0 < k) :
    (Real.log x)^2 * |ratio x| ≤ mean x k +
      (1400 + 7 * (376 + 2 * Real.log k)) * (1 + Real.log x) := by
  have he : mean x 1 =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, selbergCoeff n / n * |error (x/n) / (x/n)| := by
    apply sum_congr rfl
    intro n hn
    have h := (one_le_div (Nat.cast_pos.mpr (mem_Ioc.mp hn).1)).mpr
      ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp (mem_Ioc.mp hn).2)
    rw [one_mul, ratio, ite_eq_left h]
  have h := normalized hx
  rw [← he] at h
  rw [ratio, ite_eq_left hx]
  linarith [(abs_le.mp (mean_shift hx hk)).2]

#check scale_mean
#check mean_shift
#check shifted_majorant
#print axioms scale_mean
#print axioms mean_shift
#print axioms shifted_majorant
end HilbertPolya.Spectral.PrimeBands.Dilation
