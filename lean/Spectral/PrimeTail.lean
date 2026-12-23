import Spectral.PrimeAverage

/-! The core and tail estimates for the averaged Selberg majorant. -/

set_option autoImplicit false

namespace HilbertPolya.Spectral.PrimeBands.Dilation

open Finset ArithmeticFunction

theorem ratio_bound (x : ℝ) : |ratio x| ≤ 5 := by
  by_cases hx : 1 ≤ x
  · rw [ratio, ite_eq_left hx, abs_div, abs_of_pos (by linarith : 0 < x),
      div_le_iff₀ (by linarith : 0 < x), error, abs_le]
    have hψ : 0 ≤ psi x := sum_nonneg fun _ _ => vonMangoldt_nonneg
    have h6 := PrimeChebyshev.psi_le_six hx
    constructor <;> linarith
  · simp [ratio, hx]

theorem mean_bound {x Y b : ℝ} {K : ℕ} (hx : 1 ≤ x) (hY : 1 ≤ Y) (hb : 0 ≤ b)
    (hK : 1 ≤ K)
    (hgood : ∀ y : ℝ, Y ≤ y → (∑ k ∈ Finset.Ioc 0 K, |ratio (y/k)|) ≤ K * b) :
    (∑ k ∈ Finset.Ioc 0 K, mean x k) ≤
      K * (b * ((Real.log x)^2 + 2*Real.log x + 188) + 5*Y*(2*Real.log x + 188)) := by
  have hp : 0 < x := by linarith
  have hY₀ : 0 ≤ Y := by linarith
  have hK₀ : (0 : ℝ) ≤ K := by exact_mod_cast (show 0 ≤ K by omega)
  have ha : (∑ d ∈ Ioc 0 ⌊x⌋₊, selbergCoeff d) ≤ x * (2*Real.log x + 188) := by
    linarith only [(abs_le.mp (sum_bound hx)).2]
  have hm : (∑ d ∈ Ioc 0 ⌊x⌋₊, selbergCoeff d / d) ≤ (Real.log x)^2 + 2*Real.log x + 188 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [mass hx, ha]
  have hb' (d : ℕ) (hd : 0 < d) : (∑ k ∈ Ioc 0 K, |ratio (x/d/k)|) ≤
      K * (b + 5*Y*(d : ℝ)/x) := by
    have hd₁ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have htail₀ : 0 ≤ 5*Y*(d : ℝ)/x := by positivity
    by_cases hy : Y ≤ x/d
    · exact (hgood _ hy).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail₀) hK₀)
    · have ht : 5 ≤ 5*Y*(d : ℝ)/x := by
        rw [le_div_iff₀ hp]
        have h := (div_lt_iff₀ hd₁).mp (lt_of_not_ge hy)
        linarith
      calc
        _ ≤ ∑ _ ∈ Ioc 0 K, (5 : ℝ) := sum_le_sum fun _ _ => ratio_bound _
        _ = K * 5 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK₀
  calc
    _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, (selbergCoeff d / d) * (∑ k ∈ Ioc 0 K, |ratio (x/d/k)|) := by
      unfold mean
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [Nat.cast_mul, div_div, mul_comm (d : ℝ)]
    _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, (selbergCoeff d / d) * (K * (b + 5*Y*(d : ℝ)/x)) := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left (hb' d (mem_Ioc.mp hd).1)
        (div_nonneg (selbergCoeff_nonneg d) (Nat.cast_nonneg d))
    _ = K * (b * (∑ d ∈ Ioc 0 ⌊x⌋₊, selbergCoeff d / d) +
          (5*Y/x) * ∑ d ∈ Ioc 0 ⌊x⌋₊, selbergCoeff d) := by
      simp only [mul_add, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d hd
      have hd₁ : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
      field_simp
    _ ≤ K * (b * ((Real.log x)^2 + 2*Real.log x + 188) +
          (5*Y/x) * (x * (2*Real.log x + 188))) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hm hb)
          (mul_le_mul_of_nonneg_left ha (by positivity))) hK₀
    _ = _ := by field_simp

#check ratio_bound
#check mean_bound
#print axioms ratio_bound
#print axioms mean_bound

end HilbertPolya.Spectral.PrimeBands.Dilation
