import Spectral.Dilation
import Mathlib.Algebra.BigOperators.Intervals

/-! The finite dilation identity used in discrete Abel summation. -/

set_option autoImplicit false

namespace HilbertPolya.Spectral.PrimeBands.Dilation

open Finset

theorem abel_mul (a f : ℕ → ℝ) {k N : ℕ} (hk : 0 < k) (hf : f (N+1) = 0) :
    (∑ d ∈ Finset.Ioc 0 (N/k), a d * f (k*d)) =
      ∑ i ∈ Finset.Ioc 0 N, (∑ d ∈ Finset.Ioc 0 (i/k), a d) * (f i - f (i+1)) := by
  symm
  calc
    _ = ∑ i ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N/k),
          if k*d ≤ i then a d * (f i - f (i+1)) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter, sum_mul]
      have hs : (Ioc 0 (N/k)).filter (fun d => k*d ≤ i) = Ioc 0 (i/k) := by
        ext d
        have hdiv : d ≤ i/k ↔ k*d ≤ i := by
          rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm d k]
        simp only [mem_filter, mem_Ioc, ← hdiv]
        have hmono : i/k ≤ N/k := Nat.div_le_div_right (mem_Ioc.mp hi).2
        omega
      rw [hs]
    _ = ∑ d ∈ Ioc 0 (N/k), ∑ i ∈ Ioc 0 N,
          if k*d ≤ i then a d * (f i - f (i+1)) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hkd : 0 < k*d := Nat.mul_pos hk (mem_Ioc.mp hd).1
      have hN : k*d ≤ N := by
        simpa only [Nat.mul_comm d k] using (Nat.le_div_iff_mul_le hk).mp (mem_Ioc.mp hd).2
      rw [← sum_filter, show (Ioc 0 N).filter (fun i => k*d ≤ i) = Icc (k*d) N by
        ext i
        simp only [mem_filter, mem_Ioc, mem_Icc]
        omega, ← mul_sum]
      apply congrArg (fun s : ℝ => a d * s)
      calc
        _ = ∑ i ∈ Icc (k*d) N, ((-f (i+1)) - (-f i)) := by
          apply sum_congr rfl
          intro i _
          ring
        _ = f (k*d) := by
          simpa only [hf, neg_zero, zero_sub, neg_neg] using (sum_Icc_sub hN (fun i => -f i))

#check abel_mul
#print axioms abel_mul

end HilbertPolya.Spectral.PrimeBands.Dilation
