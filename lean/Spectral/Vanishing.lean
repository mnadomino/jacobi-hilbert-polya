import Spectral.FiniteDeficit
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-!
Spectral pilot. Lean v4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
C594 (2), workstreams/2026-12-13-trace-deficit.md. Scalar and finite-family implications.
Supplying the unbounded family from the arithmetic argument is downstream of
RH-strength estimates. No such estimate is established here.
-/

namespace HilbertPolya.Spectral

/-- Both Δ and L are fixed before choosing the precision. Any lower cutoff
on admissible precisions can be absorbed into the requested lower bound N. -/
theorem deficit_eq_zero_of_unbounded_precision {Δ L : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ Δ ≤ L * (1 / (2 * (J : ℝ) + 100)) ^ 2) :
    Δ = 0 := by
  by_contra hne
  have hpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (L / Δ)
  obtain ⟨J, hNJ, hJ⟩ := h N
  have hj : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
  have hden : 0 < 2 * (J : ℝ) + 100 := by linarith
  have hlarge : L / Δ < (2 * (J : ℝ) + 100) ^ 2 := by
    apply lt_of_lt_of_le (hN.trans_le (Nat.cast_le.mpr hNJ))
    nlinarith [sq_nonneg (J : ℝ)]
  rw [one_div, inv_pow, ← div_eq_mul_inv] at hJ
  have hu := (le_div_iff₀ (pow_pos hden 2)).mp hJ
  have hl := (div_lt_iff₀ hpos).mp hlarge
  rw [mul_comm Δ] at hu
  exact (not_lt_of_ge hu) hl

/-- A fixed family may use different witnesses J as the requested cutoff
grows. The bound must hold on that family for the chosen J. -/
theorem finiteDeficit_zero_of_unbounded_precision {ι : Type*}
    {t : Finset ι} {s : ι → ℂ}
    (hs : ∀ i ∈ t, s i ≠ 0) (hstrip : ∀ i ∈ t, |(s i).im| ≤ 1)
    (hg : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ ∀ i ∈ t, |(s i).im| ≤
      51 * deficitKappa J + gaussianD (deficitKappa J) * ‖s i‖ ^ 2) :
    finiteDeficit t s = 0 := by
  apply deficit_eq_zero_of_unbounded_precision
    (L := 5202 * (∑ i ∈ t, modeWeight (s i) ^ 2) + (∑ i ∈ t, modeWeight (s i)) / 50)
    (finiteDeficit_nonneg hs)
  intro N
  obtain ⟨J, hJ, hgauss⟩ := hg (max N 100000)
  obtain ⟨hNJ, hcut⟩ := max_le_iff.mp hJ
  exact ⟨J, hNJ, (finiteDeficit_bound hcut hs hstrip hgauss).2⟩

#print axioms deficit_eq_zero_of_unbounded_precision
#print axioms finiteDeficit_zero_of_unbounded_precision

end HilbertPolya.Spectral
