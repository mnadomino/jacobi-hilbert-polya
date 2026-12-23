import Spectral.Vanishing
import Mathlib.Tactic.NormNum

/-!
Spectral pilot. Lean v4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
See manuscript/operator/vanishing-variance.md. The analytic comparison giving
the family of scalar inequalities remains an explicit premise. No assumptions
on a sequence of maximizing modes or uniform Gaussian trace bounds are used.
-/

noncomputable section
namespace HilbertPolya.Spectral

/-- The scalar tests for the sign of the mode with larger shifted real part. -/
def varianceTests (κ : ℝ) (s : ℂ) : Prop :=
  ∀ v : ℝ, 0 < v → v ≤ κ ^ 2 / 200 →
    |s.im| + v / 2 * ((|s.im| - 1 / 2) ^ 2 - s.re ^ 2) ≤ 50 * κ

/-- A single violating mode determines a fixed positive variance coefficient. -/
theorem strip_of_varianceTests {κ : ℝ} {s : ℂ} (hk : 0 < κ)
    (h : varianceTests κ s) : |s.im| ≤ 50 * κ := by
  by_contra hbad
  have he : 0 < |s.im| - 50 * κ := sub_pos.mpr (lt_of_not_ge hbad)
  have hd : 0 < 1 + s.re ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  let v := min (κ ^ 2 / 200) ((|s.im| - 50 * κ) / (1 + s.re ^ 2))
  have hv : 0 < v := lt_min (div_pos (pow_pos hk 2) (by norm_num)) (div_pos he hd)
  have hsmall : v * (1 + s.re ^ 2) ≤ |s.im| - 50 * κ :=
    (le_div_iff₀ hd).mp (min_le_right _ _)
  have hpos := mul_nonneg hv.le (sq_nonneg (|s.im| - 1 / 2))
  have ht := h v hv (min_le_left _ _)
  linarith only [ht, hpos, hsmall, hv, he]

theorem scalarDeficit_of_varianceTests {κ : ℝ} {s : ℂ} (hk : 0 < κ)
    (hs : s ≠ 0) (h : varianceTests κ s) :
    scalarDeficit s ≤ 5000 * modeWeight s ^ 2 * κ ^ 2 := by
  have hstrip := strip_of_varianceTests hk h
  have hsq : s.im ^ 2 ≤ (50 * κ) ^ 2 := by
    rw [← sq_abs s.im, pow_two, pow_two]
    exact mul_le_mul hstrip hstrip (abs_nonneg _) ((abs_nonneg _).trans hstrip)
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  rw [scalarDeficit_eq hs]
  calc
    _ ≤ 2 * (50 * κ) ^ 2 / ‖s‖ ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num)) (pow_nonneg (norm_nonneg _) 4)
    _ = _ := by
      unfold modeWeight
      field_simp; ring

/-- Indexed occurrences are retained even when parameters coincide. -/
theorem finiteDeficit_of_varianceTests {ι : Type*} {t : Finset ι} {s : ι → ℂ}
    {κ : ℝ} (hk : 0 < κ) (hs : ∀ i ∈ t, s i ≠ 0)
    (h : ∀ i ∈ t, varianceTests κ (s i)) :
    finiteDeficit t s ≤ (5000 * ∑ i ∈ t, modeWeight (s i) ^ 2) * κ ^ 2 := by
  rw [finiteDeficit_eq_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => scalarDeficit_of_varianceTests hk (hs i hi) (h i hi)

theorem finiteDeficit_vanishes_of_varianceTests {ι : Type*}
    {t : Finset ι} {s : ι → ℂ} (hs : ∀ i ∈ t, s i ≠ 0)
    (h : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ ∀ i ∈ t, varianceTests (deficitKappa J) (s i)) :
    finiteDeficit t s = 0 := by
  apply deficit_eq_zero_of_unbounded_precision
    (L := 5000 * ∑ i ∈ t, modeWeight (s i) ^ 2) (finiteDeficit_nonneg hs)
  intro N
  obtain ⟨J, hNJ, ht⟩ := h N
  have hk : 0 < deficitKappa J := by
    have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
    unfold deficitKappa
    exact div_pos one_pos (by linarith only [hJ])
  exact ⟨J, hNJ, finiteDeficit_of_varianceTests hk hs ht⟩

/-- The individual comparison can be applied before any summation. Even the
precision witnesses may depend on this one parameter. -/
theorem im_eq_zero_of_varianceTests {s : ℂ}
    (h : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ varianceTests (deficitKappa J) s) :
    s.im = 0 := by
  have hz : |s.im| ^ 2 = 0 := by
    apply deficit_eq_zero_of_unbounded_precision (L := 2500) (sq_nonneg _)
    intro N
    obtain ⟨J, hNJ, hJ⟩ := h N
    have hJ' : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
    have hk : 0 < deficitKappa J := by
      unfold deficitKappa
      exact div_pos one_pos (by linarith only [hJ'])
    have ha := strip_of_varianceTests hk hJ
    refine ⟨J, hNJ, ?_⟩
    calc
      _ ≤ (50 * deficitKappa J) ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_le_mul ha ha (abs_nonneg _) ((abs_nonneg _).trans ha)
      _ = _ := by unfold deficitKappa; ring
  rw [sq_abs, pow_two] at hz
  exact (mul_eq_zero.mp hz).elim id id

/-- An arbitrary index type can record all occurrences with repetitions. For
each even observable the two indexed functions agree, before treating any
convergence question. This applies to the symmetrized test and each factor. -/
theorem radial_eq_of_varianceTests {ι : Type*} {s : ι → ℂ}
    (h : ∀ i, ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ varianceTests (deficitKappa J) (s i))
    (F : ℂ → ℂ) (heven : ∀ z, F (-z) = F z) :
    (fun i => F (‖s i‖ : ℂ)) = fun i => F (s i) := by
  funext i
  have hr : s i = ((s i).re : ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact im_eq_zero_of_varianceTests (h i)
  rw [hr, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total 0 (s i).re with hpos | hneg
  · rw [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg, Complex.ofReal_neg, heven]

#print axioms im_eq_zero_of_varianceTests
#print axioms radial_eq_of_varianceTests
#print axioms strip_of_varianceTests
#print axioms scalarDeficit_of_varianceTests
#print axioms finiteDeficit_of_varianceTests
#print axioms finiteDeficit_vanishes_of_varianceTests

end HilbertPolya.Spectral
