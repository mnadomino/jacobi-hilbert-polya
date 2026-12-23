import Spectral.ModeBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Spectral pilot. Lean v4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
C594 §§1–2 in workstreams/2026-12-13-trace-deficit.md, finite versions of
(3) and the first line of (2). The indices enumerate occurrences of opposite
pairs. Distinct indices can have equal parameters. No trace limit is taken.
-/

noncomputable section
namespace HilbertPolya.Spectral

open scoped BigOperators

variable {ι : Type*}

/-- The two finite traces use exactly the same indices, including repetitions. -/
def finiteDeficit (t : Finset ι) (s : ι → ℂ) : ℝ :=
  (∑ i ∈ t, modeWeight (s i)) - (∑ i ∈ t, ((s i) ^ 2)⁻¹).re

theorem finiteDeficit_eq_sum (t : Finset ι) (s : ι → ℂ) :
    finiteDeficit t s = ∑ i ∈ t, scalarDeficit (s i) := by
  simp only [finiteDeficit, scalarDeficit, Complex.re_sum, Finset.sum_sub_distrib]

theorem finiteDeficit_eq {t : Finset ι} {s : ι → ℂ} (hs : ∀ i ∈ t, s i ≠ 0) :
    finiteDeficit t s = ∑ i ∈ t, 2 * (s i).im ^ 2 / ‖s i‖ ^ 4 := by
  rw [finiteDeficit_eq_sum]
  exact Finset.sum_congr rfl fun i hi => scalarDeficit_eq (hs i hi)

theorem finiteDeficit_nonneg {t : Finset ι} {s : ι → ℂ} (hs : ∀ i ∈ t, s i ≠ 0) :
    0 ≤ finiteDeficit t s := by
  rw [finiteDeficit_eq_sum]
  exact Finset.sum_nonneg fun i hi => scalarDeficit_nonneg (hs i hi)

/-- Only the upper bound requires the two estimates at the common precision J. -/
theorem finiteDeficit_bound {J : ℕ} {t : Finset ι} {s : ι → ℂ}
    (hJ : 100000 ≤ J) (hs : ∀ i ∈ t, s i ≠ 0)
    (hstrip : ∀ i ∈ t, |(s i).im| ≤ 1)
    (hgauss : ∀ i ∈ t, |(s i).im| ≤
      51 * deficitKappa J + gaussianD (deficitKappa J) * ‖s i‖ ^ 2) :
    0 ≤ finiteDeficit t s ∧
    finiteDeficit t s ≤
      (5202 * (∑ i ∈ t, modeWeight (s i) ^ 2) + (∑ i ∈ t, modeWeight (s i)) / 50) *
        deficitKappa J ^ 2 := by
  refine ⟨finiteDeficit_nonneg hs, ?_⟩
  rw [finiteDeficit_eq_sum]
  calc
    _ ≤ ∑ i ∈ t, (5202 * modeWeight (s i) ^ 2 + modeWeight (s i) / 50) *
          deficitKappa J ^ 2 :=
      Finset.sum_le_sum fun i hi => mode_bound hJ (hs i hi) (hstrip i hi) (hgauss i hi)
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [div_eq_mul_inv, Finset.sum_mul]

#print axioms finiteDeficit_eq_sum
#print axioms finiteDeficit_eq
#print axioms finiteDeficit_nonneg
#print axioms finiteDeficit_bound

end HilbertPolya.Spectral
