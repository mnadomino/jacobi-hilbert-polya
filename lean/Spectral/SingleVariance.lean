import Spectral.PairedLimits
import Mathlib.Tactic.Ring

/-!
Spectral pilot.
One positive variance coefficient per precision suffices when precisions
are unbounded. The prime estimate and the deduction of the inequality for
each signed pair are separate mathematical inputs. The proof below assumes
neither a bound on the real part uniform in the occurrences nor simplicity.
-/

noncomputable section
namespace HilbertPolya.Spectral

/-- Test at v = κ² / 200 for the sign with larger shifted real part. -/
def singleVarianceTest (κ : ℝ) (s : ℂ) : Prop :=
  |s.im| + κ ^ 2 / 400 * ((|s.im| - 1 / 2) ^ 2 - s.re ^ 2) ≤ 50 * κ

private theorem scale_bounds (J : ℕ) :
    0 ≤ deficitKappa J ∧ deficitKappa J ≤ 1 := by
  have hn : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
  have hd : 0 < 2 * (J : ℝ) + 100 := by linarith
  unfold deficitKappa
  exact ⟨(div_pos one_pos hd).le, (div_le_iff₀ hd).mpr (by linarith)⟩

/-- At the chosen variance the nonnegative square can be discarded. -/
theorem singleVariance_pointwise {s : ℂ} {κ : ℝ}
    (h : singleVarianceTest κ s) :
    |s.im| ≤ 50 * κ + κ ^ 2 * s.re ^ 2 / 400 := by
  have hdrop := mul_nonneg (sq_nonneg κ) (sq_nonneg (|s.im| - 1 / 2))
  unfold singleVarianceTest at h
  calc
    |s.im| ≤ |s.im| + κ ^ 2 * (|s.im| - 1 / 2) ^ 2 / 400 :=
      le_add_of_nonneg_right (div_nonneg hdrop (by norm_num))
    _ = (|s.im| + κ ^ 2 / 400 * ((|s.im| - 1 / 2) ^ 2 - s.re ^ 2))
          + κ ^ 2 * s.re ^ 2 / 400 := by ring
    _ ≤ _ := add_le_add h le_rfl

/-- The majorant is allowed to depend on this occurrence. -/
theorem singleVariance_bound {s : ℂ} {J : ℕ}
    (h : singleVarianceTest (deficitKappa J) s) :
    |s.im| ≤ (50 + s.re ^ 2 / 400) * deficitKappa J := by
  obtain ⟨hk, hk1⟩ := scale_bounds J
  have hk2 : deficitKappa J ^ 2 ≤ deficitKappa J := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hk1 hk
  have hrem := mul_le_mul_of_nonneg_right hk2 (sq_nonneg s.re)
  have hp := singleVariance_pointwise h
  calc
    _ ≤ 50 * deficitKappa J + deficitKappa J ^ 2 * s.re ^ 2 / 400 := hp
    _ ≤ 50 * deficitKappa J + deficitKappa J * s.re ^ 2 / 400 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hrem (by norm_num))
    _ = _ := by ring

theorem im_eq_zero_of_singleVariance {s : ℂ}
    (h : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ singleVarianceTest (deficitKappa J) s) :
    s.im = 0 := by
  have hz : |s.im| ^ 2 = 0 := by
    apply deficit_eq_zero_of_unbounded_precision
      (L := (50 + s.re ^ 2 / 400) ^ 2) (sq_nonneg _)
    intro N
    obtain ⟨J, hNJ, hJ⟩ := h N
    have hb := singleVariance_bound hJ
    refine ⟨J, hNJ, ?_⟩
    calc
      _ ≤ ((50 + s.re ^ 2 / 400) * deficitKappa J) ^ 2 := by
        simpa only [pow_two] using
          (mul_le_mul hb hb (abs_nonneg _) ((abs_nonneg _).trans hb))
      _ = _ := mul_pow _ _ 2
  rw [pow_two] at hz
  have ha : |s.im| = 0 := (mul_eq_zero.mp hz).elim id id
  exact abs_eq_zero.mp ha

/-- Supply the hypothesis of the paired sum, product and fiber results.
This direction first proves reality, then bounds each smaller variance. -/
theorem occurrenceTests_of_singleVariance {ι : Type*} {s : ι → ℂ}
    (h : ∀ i, ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ singleVarianceTest (deficitKappa J) (s i)) :
    OccurrenceTests s := by
  intro i N
  refine ⟨N, le_rfl, ?_⟩
  intro v hv hvmax
  rw [im_eq_zero_of_singleVariance (h i), abs_zero]
  obtain ⟨hk, hk1⟩ := scale_bounds N
  have hk2 : deficitKappa N ^ 2 ≤ deficitKappa N := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hk1 hk
  have hrem := mul_nonneg hv.le (sq_nonneg (s i).re)
  have hv' : v ≤ deficitKappa N / 200 :=
    hvmax.trans (div_le_div_of_nonneg_right hk2 (by norm_num))
  calc
    _ = v / 8 - v * (s i).re ^ 2 / 2 := by ring
    _ ≤ v / 8 := sub_le_self _ (div_nonneg hrem (by norm_num))
    _ ≤ _ := by linarith only [hv', hk]

#print axioms singleVariance_pointwise
#print axioms singleVariance_bound
#print axioms im_eq_zero_of_singleVariance
#print axioms occurrenceTests_of_singleVariance

end HilbertPolya.Spectral
