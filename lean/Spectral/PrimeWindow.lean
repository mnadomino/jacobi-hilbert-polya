import Spectral.PrimeAverage

/-! A fixed finite range whose harmonic mass beats the two signed blocks. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset

theorem block_sum (f : ℕ → ℝ) {l u : ℕ} (h : l ≤ u) :
    (∑ i ∈ Ioc 0 l, f i) + (∑ i ∈ Ioc l u, f i) = ∑ i ∈ Ioc 0 u, f i := by
  rw [← sum_union (by
    rw [disjoint_left]
    intro d hd ht
    exact (not_lt.mpr (mem_Ioc.mp hd).2) (mem_Ioc.mp ht).1)]
  congr 1
  ext i
  simp only [mem_union, mem_Ioc]
  omega

theorem wide_window {r : ℝ} (hr : 0 < r) :
    ∃ N K : ℕ, 1 ≤ N ∧ N ≤ K ∧ (1-r)*(N+1 : ℝ) < (1+r)*N ∧
      96 < r * ∑ i ∈ Ioc N K, (i : ℝ)⁻¹ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hn : 1 ≤ N := Nat.pos_of_ne_zero (by
    intro he
    subst N
    norm_num at hN
    exact (not_lt.mpr (by positivity)) hN)
  have hs := (div_lt_iff₀ hr).mp hN
  let H := ∑ i ∈ Ioc 0 N, (i : ℝ)⁻¹
  obtain ⟨K, hK⟩ := exists_nat_gt (max (N : ℝ) (Real.exp (H + 96/r + 2)))
  have hle : N ≤ K := by exact_mod_cast ((le_max_left ..).trans hK.le : (N : ℝ) ≤ K)
  have hl := Real.log_lt_log (Real.exp_pos _) ((le_max_right ..).trans_lt hK)
  rw [Real.log_exp] at hl
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hn.trans hle
  have hu := PrimeHarmonic.centered hk
  rw [Nat.floor_natCast] at hu
  have hg := PrimeHarmonic.correction_constant_bounds
  have hc := block_sum (fun i => (i : ℝ)⁻¹) hle
  refine ⟨N, K, hn, hle, by linarith, ?_⟩
  rw [mul_comm, ← div_lt_iff₀ hr]
  dsimp [H] at hl
  linarith [(abs_le.mp hu).1, inv_le_one_of_one_le₀ hk, hg.1]

theorem last_positive {N K : ℕ} {r : ℝ} (g : ℕ → ℝ) (hr : 0 < r) (hle : N ≤ K)
    (gap : ∀ i ∈ Ioc N K, r ≤ |g i|)
    (persist : ∀ i ∈ Ioc N K, ∀ j ∈ Icc i K, g i ≤ -r → g j ≤ -r) :
    ∃ q ∈ Icc N K, (∀ i ∈ Ioc N q, r ≤ g i) ∧ (∀ i ∈ Ioc q K, g i ≤ -r) := by
  classical
  let S := insert N ((Ioc N K).filter fun i => r ≤ g i)
  have hs : S.Nonempty := ⟨N, mem_insert_self ..⟩
  let q := S.max' hs
  have hq : q ∈ S := max'_mem S hs
  have hn : N ≤ q := le_max' S _ (mem_insert_self ..)
  have hk : q ≤ K := by
    rcases mem_insert.mp hq with e|e
    · exact e ▸ hle
    · exact (mem_Ioc.mp (mem_filter.mp e).1).2
  refine ⟨q, mem_Icc.mpr ⟨hn,hk⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_Ioc.mp hi
    have hi' := mem_Ioc.mpr ⟨a,b.trans hk⟩
    rcases le_abs.mp (gap i hi') with h|h
    · exact h
    have hh := persist i hi' q (mem_Icc.mpr ⟨b,hk⟩) (by linarith)
    rcases mem_insert.mp hq with e|e
    · omega
    · linarith [(mem_filter.mp e).2]
  · intro i hi
    obtain ⟨a,b⟩ := mem_Ioc.mp hi
    have hi' := mem_Ioc.mpr ⟨hn.trans_lt a,b⟩
    rcases le_abs.mp (gap i hi') with h|h
    · exact False.elim ((not_le.mpr a) (le_max' S i
        (mem_insert_of_mem (mem_filter.mpr ⟨hi',h⟩))))
    · linarith

#check wide_window
#check last_positive
#print axioms block_sum
#print axioms wide_window
#print axioms last_positive
end HilbertPolya.Spectral.PrimeBands.Dilation
