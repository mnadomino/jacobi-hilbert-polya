import Spectral.PrimeWindow
import Spectral.PrimeSigned
import Spectral.PrimeSigns

/-! One small value at a bounded divisor, uniformly above the chosen cutoff. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset

theorem small_value {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ y : ℝ, (K : ℝ) ≤ y →
      ∃ k ∈ Ioc 0 K, |ratio (y/k)| < r := by
  obtain ⟨N,K,hn,hle,hs,hm⟩ := wide_window hr
  refine ⟨K, hn.trans hle, ?_⟩
  intro y hy
  let g := fun i : ℕ => error (y/i) / (y/i)
  have hy' {j : ℕ} (hj : j ≤ K) : (j : ℝ) ≤ y :=
    (Nat.cast_le.mpr hj).trans hy
  by_contra! h
  have gap (i : ℕ) (hi : i ∈ Ioc N K) : r ≤ |g i| := by
    obtain ⟨a,b⟩ := mem_Ioc.mp hi
    have hp : 0 < i := lt_of_le_of_lt (Nat.zero_le N) a
    have hz := h i (mem_Ioc.mpr ⟨hp,b⟩)
    rw [ratio, ite_eq_left ((one_le_div (Nat.cast_pos.mpr hp)).mpr (hy' b))] at hz
    exact hz
  have persist : ∀ i ∈ Ioc N K, ∀ j ∈ Icc i K, g i ≤ -r → g j ≤ -r := by
    intro i hi j hj
    obtain ⟨a,_⟩ := mem_Ioc.mp hi
    obtain ⟨c,d⟩ := mem_Icc.mp hj
    apply no_flip hr hs hn a.le c (hy' d)
    intro l hl
    obtain ⟨e,f⟩ := mem_Icc.mp hl
    exact gap _ (mem_Ioc.mpr ⟨a.trans_le e, f.trans d⟩)
  obtain ⟨q,hq,hpos,hneg⟩ := last_positive g hr hle gap persist
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  let f := fun i : ℕ => g i / i
  have b (i : ℕ) (hi : N ≤ i) (hj : i ≤ K) :
      |∑ d ∈ Ioc 0 i, f d| ≤ 24 := signed_bound (hn.trans hi) (hy' hj)
  have bN := (abs_le.mp (b N le_rfl hle)).1
  have bq := (abs_le.mp (b q hl hu)).2
  have bK := (abs_le.mp (b K hle le_rfl)).1
  have hp : r * (∑ d ∈ Ioc N q, (d : ℝ)⁻¹) ≤ ∑ d ∈ Ioc N q, f d := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hpos d hd) (Nat.cast_nonneg d)
  have hm' : (∑ d ∈ Ioc q K, f d) ≤ -r * ∑ d ∈ Ioc q K, (d : ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hneg d hd) (Nat.cast_nonneg d)
  have he : (∑ d ∈ Ioc N q, (d : ℝ)⁻¹) + (∑ d ∈ Ioc q K, (d : ℝ)⁻¹) =
      ∑ d ∈ Ioc N K, (d : ℝ)⁻¹ := by
    let w := fun i : ℕ => (i : ℝ)⁻¹
    linarith only [block_sum w hl, block_sum w hu, block_sum w hle]
  rw [← he, mul_add] at hm
  linarith only [block_sum f hl, block_sum f hu, bN,bq,bK,hp,hm',hm]

#check small_value
#print axioms small_value
end HilbertPolya.Spectral.PrimeBands.Dilation
