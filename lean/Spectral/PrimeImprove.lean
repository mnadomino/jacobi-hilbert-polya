import Spectral.PrimeAverage

namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset

theorem improve {r b Y : ℝ} {K : ℕ} (hr : 0 < r) (hb : 2*r ≤ b)
    (hY : 1 ≤ Y) (hK : 1 ≤ K)
    (hold : ∀ x : ℝ, Y ≤ x → |ratio x| ≤ b)
    (hsmall : ∀ y : ℝ, (K : ℝ) ≤ y →
      ∃ k ∈ Finset.Ioc 0 K, |ratio (y/k)| < r) :
    ∀ y : ℝ, K*Y ≤ y →
      (∑ k ∈ Finset.Ioc 0 K, |ratio (y/k)|) ≤ K * (b - r/K) := by
  intro y hy
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hK)
  have hKY : (K : ℝ) ≤ y := by nlinarith
  obtain ⟨k, hk, hkr⟩ := hsmall y hKY
  have hbound : ∀ d ∈ Finset.Ioc 0 K, |ratio (y/d)| ≤ b := by
    intro d hd
    obtain ⟨hdpos, hdK⟩ := Finset.mem_Ioc.mp hd
    have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hdKR : (d : ℝ) ≤ K := by exact_mod_cast hdK
    apply hold
    apply (le_div_iff₀ hdposR).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hdKR) (by linarith : 0 ≤ Y)]
  have hsum : (∑ d ∈ (Finset.Ioc 0 K).erase k, |ratio (y/d)|) ≤
      ((Finset.Ioc 0 K).erase k).card * b := by
    calc
      _ ≤ ∑ _d ∈ (Finset.Ioc 0 K).erase k, b := by
        apply Finset.sum_le_sum
        intro d hd
        exact hbound d (Finset.mem_of_mem_erase hd)
      _ = _ := by simp
  have hcard : ((Finset.Ioc 0 K).erase k).card + 1 = K := by
    simpa using Finset.card_erase_add_one hk
  have hcardR : (((Finset.Ioc 0 K).erase k).card : ℝ) + 1 = K := by exact_mod_cast hcard
  have heq := Finset.sum_erase_add (Finset.Ioc 0 K) (fun d => |ratio (y/d)|) hk
  have hrb : r ≤ b := by linarith
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have htarget : (K : ℝ) * (b - r / K) = K*b-r := by field_simp
  rw [htarget]
  nlinarith

#check improve
#print axioms improve
end HilbertPolya.Spectral.PrimeBands.Dilation
