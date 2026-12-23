import Spectral.PrimeMajor


/-! Prefix discrepancies and variation at the final jump for the dilation estimate. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset ArithmeticFunction
open scoped ArithmeticFunction

def partialA (i : ℕ) := ∑ d ∈ Ioc 0 i, selbergCoeff d

theorem prefix_bound {k i : ℕ} (hk : 0 < k) (hi : 0 < i) :
    |partialA i - k * partialA (i/k)| ≤ (376 + 2 * Real.log k) * i := by
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi₀ : (0 : ℝ) < i := by linarith
  have h : |partialA i - 2*i*Real.log i| ≤ 188*i := by
    simpa only [partialA, Nat.floor_natCast] using sum_bound hi'
  by_cases hki : k ≤ i
  · have ht := sum_bound ((one_le_div hp).mpr (show (k : ℝ) ≤ i by exact_mod_cast hki))
    have hf : ⌊(i : ℝ)/k⌋₊ = i/k := by
      have hh (d : ℕ) : d ≤ ⌊(i : ℝ)/k⌋₊ ↔ d ≤ i/k := by
        rw [Nat.le_floor_iff (div_nonneg hi₀.le hp.le), le_div_iff₀ hp, Nat.le_div_iff_mul_le hk]
        norm_cast
      exact le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)
    rw [hf, Real.log_div hi₀.ne' hp.ne'] at ht
    have hc := mul_le_mul_of_nonneg_left ht hp.le
    change (k : ℝ)*|partialA (i/k) - 2*(i/k : ℝ)*(Real.log i - Real.log k)| ≤ _ at hc
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp,
      show (k : ℝ) * (partialA (i/k) - 2*(i/k : ℝ)*(Real.log i - Real.log k)) =
        k * partialA (i/k) - 2*i*(Real.log i - Real.log k) by field_simp,
      show (k : ℝ) * (188*(i/k : ℝ)) = 188*i by field_simp] at hc
    have hz := mul_nonneg hi₀.le (Real.log_nonneg (show (1 : ℝ) ≤ k by exact_mod_cast hk))
    rw [abs_le] at h hc ⊢
    constructor <;> linarith
  · have hz : partialA (i/k) = 0 := by simp [partialA, Nat.div_eq_of_lt (lt_of_not_ge hki)]
    rw [hz, mul_zero, sub_zero, abs_of_nonneg (show 0 ≤ partialA i from
      sum_nonneg fun n _ => selbergCoeff_nonneg n)]
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_log hi₀
      (show (i : ℝ) ≤ k by exact_mod_cast (lt_of_not_ge hki).le)) hi₀.le
    linarith [(abs_le.mp h).2]

def samples (x : ℝ) (i : ℕ) : ℝ := if i ≤ ⌊x⌋₊ then |error (x/i)| else 0
def budget (x : ℝ) (i : ℕ) : ℝ := if i ≤ ⌊x⌋₊ then psi (x/i) + x/i else 0

theorem variation {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i ∈ Ioc 0 ⌊x⌋₊) :
    |samples x i - samples x (i+1)| ≤ budget x i - budget x (i+1) := by
  have hp : 0 ≤ x := by linarith
  obtain ⟨hi, hu⟩ := mem_Ioc.mp hi
  simp only [samples, budget, ite_eq_left hu]
  by_cases h : i+1 ≤ ⌊x⌋₊
  · simp only [ite_eq_left h]
    have hdiv : x / ↑(i+1 : ℕ) ≤ x / i :=
      div_le_div_of_nonneg_left hp (Nat.cast_pos.mpr hi) (by simp)
    have hm : psi (x / ↑(i+1 : ℕ)) ≤ psi (x/i) := by
      apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.floor_mono hdiv))
      exact fun n _ _ => vonMangoldt_nonneg (n := n)
    refine (abs_abs_sub_abs_le ..).trans ?_
    rw [error, error, abs_le]
    constructor <;> linarith
  · simp only [ite_eq_right h, sub_zero, abs_abs, error]
    exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (show 0 ≤ psi (x/i) from
      sum_nonneg fun _ _ => vonMangoldt_nonneg), abs_of_nonneg (div_nonneg hp (Nat.cast_nonneg _))])

theorem budget_sum {x : ℝ} (hx : 1 ≤ x) :
    (∑ i ∈ Ioc 0 ⌊x⌋₊, budget x i) ≤ 7*x*(1+Real.log x) := by
  have hf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hc := Real.strictAnti_eulerMascheroniSeq'.antitone hf
  rw [Real.eulerMascheroniSeq'_one, Real.eulerMascheroniSeq', ite_eq_right (by omega)] at hc
  have hh : (∑ i ∈ Ioc 0 ⌊x⌋₊, (i : ℝ)⁻¹) ≤ 1 + Real.log x := by
    rw [PrimeHarmonic.sum_inv_eq_harmonic]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hf) (Nat.floor_le (by linarith : 0 ≤ x))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (show 0 ≤ 7*x by linarith))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  have h := PrimeChebyshev.psi_le_six ((one_le_div (Nat.cast_pos.mpr hl)).mpr
    ((Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hu))
  rw [budget, ite_eq_left hu, show 7*x*(i : ℝ)⁻¹ = 7*(x/i) by ring]
  linarith

#check prefix_bound
#check variation
#check budget_sum
#print axioms prefix_bound
#print axioms variation
#print axioms budget_sum
end HilbertPolya.Spectral.PrimeBands.Dilation
