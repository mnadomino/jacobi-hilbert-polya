import Spectral.PrimeError

namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset ArithmeticFunction
open scoped ArithmeticFunction

private theorem psi_mono_local {x y : ℝ} (h : x ≤ y) : psi x ≤ psi y := by
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (Nat.floor_mono h))
  intro n _ _
  exact vonMangoldt_nonneg

theorem no_flip {r y : ℝ} {N i j : ℕ} (hr : 0 < r)
    (hN : (1-r)*(N+1 : ℝ) < (1+r)*N) (hn : 1 ≤ N)
    (hi : N ≤ i) (hj : i ≤ j) (hy : (j : ℝ) ≤ y)
    (hgap : ∀ d ∈ Finset.Icc i j, r ≤ |error (y/d) / (y/d)|)
    (hneg : error (y/i) / (y/i) ≤ -r) :
    error (y/j) / (y/j) ≤ -r := by
  have hposy : 0 < y := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast (le_trans hn (le_trans hi hj))
    linarith
  have step : ∀ d : ℕ, i ≤ d → d < j →
      error (y/d) / (y/d) ≤ -r → error (y/(d+1)) / (y/(d+1)) ≤ -r := by
    intro d hd hdj hnegd
    have hdN : N ≤ d := le_trans hi hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < N) hdN)
    have hspos : (0 : ℝ) < ((d : ℝ)+1) := by positivity
    have hdy : (0 : ℝ) < y/d := div_pos hposy hdpos
    have hsy : (0 : ℝ) < y/((d : ℝ)+1) := div_pos hposy hspos
    have horder : y/((d : ℝ)+1) ≤ y/d := by
      apply div_le_div_of_nonneg_left hposy.le hdpos
      exact_mod_cast (Nat.le_succ d)
    have hm := psi_mono_local horder
    have hlow := (div_le_iff₀ hdy).mp hnegd
    have hgapd := hgap (d+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    push_cast at hgapd
    by_contra hfail
    have hg : r ≤ error (y/((d : ℝ)+1)) / (y/((d : ℝ)+1)) := by
      have hnlt : -r < error (y/((d : ℝ)+1)) / (y/((d : ℝ)+1)) := lt_of_not_ge hfail
      rcases le_total 0 (error (y/((d : ℝ)+1)) / (y/((d : ℝ)+1))) with hp | hp
      · simpa [abs_of_nonneg hp] using hgapd
      · rw [abs_of_nonpos hp] at hgapd
        linarith
    have hhigh := (le_div_iff₀ hsy).mp hg
    have hpineq : (1+r)*(y/((d : ℝ)+1)) ≤ (1-r)*(y/d) := by
      dsimp [error] at hlow hhigh
      nlinarith
    have hfactor : 0 < y / ((d : ℝ) * ((d : ℝ)+1)) := by positivity
    have hscaled : ((1+r)*(d : ℝ)) * (y / ((d : ℝ) * ((d : ℝ)+1))) ≤
        ((1-r)*((d : ℝ)+1)) * (y / ((d : ℝ) * ((d : ℝ)+1))) := by
      convert hpineq using 1 <;> field_simp
    have hbad := le_of_mul_le_mul_right hscaled hfactor
    have hcast : (N : ℝ) ≤ d := by exact_mod_cast hdN
    nlinarith
  have hall : ∀ d : ℕ, i ≤ d → d ≤ j → error (y/d) / (y/d) ≤ -r := by
    intro d hid
    induction d, hid using Nat.le_induction with
    | base => intro _; exact hneg
    | succ d hdi ih =>
      intro hdj
      simpa only [Nat.cast_add, Nat.cast_one] using step d hdi (by omega) (ih (by omega))
  exact hall j hj le_rfl

#check no_flip
#print axioms no_flip
end HilbertPolya.Spectral.PrimeBands.Dilation
