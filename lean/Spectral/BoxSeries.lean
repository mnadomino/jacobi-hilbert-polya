import Spectral.BoxData
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergence of rational box sums with a growing cutoff. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.GreedyCost.Box
open Filter Topology MeasureTheory

private theorem tends_endpoint {a : ℕ → ℕ → ℝ} {x g : ℕ → ℝ} {s : ℝ}
    (h : ∀ k, Tendsto (fun d => a d k) atTop (𝓝 (x k)))
    (bound : ∀ d k, |a d k| ≤ g k) (hs : HasSum x s) (hg : Summable g) :
    Tendsto (fun d => ∑ k ∈ Finset.range (d+1), a d k) atTop (𝓝 s) := by
  let F (d k : ℕ) := if k ∈ Finset.range (d+1) then a d k else 0
  have hF (d k : ℕ) : ‖F d k‖ ≤ g k := by
    rw [Real.norm_eq_abs]
    unfold F
    split
    · exact bound d k
    · rw [abs_zero]
      exact (abs_nonneg _).trans (bound d k)
  have hlim (k : ℕ) : Tendsto (fun d => F d k) atTop (𝓝 (x k)) := by
    apply (h k).congr'
    filter_upwards [eventually_ge_atTop k] with d hd
    exact (ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).symm
  have ht := tendsto_integral_of_dominated_convergence
    (μ := Measure.count) (F := F) (f := x) g
    (fun d => (measurable_of_countable (F d)).aestronglyMeasurable)
    (integrable_count_iff.mpr hg.norm)
    (fun d => Eventually.of_forall (hF d)) (Eventually.of_forall hlim)
  have hx : ∫ k, x k ∂Measure.count = s := by
    rw [integral_countable (integrable_count_iff.mpr hs.summable.norm)]
    simpa [measureReal_def] using hs.tsum_eq
  rw [hx] at ht
  apply ht.congr'
  refine Eventually.of_forall fun d => ?_
  change (∫ k, F d k ∂Measure.count) = ∑ k ∈ Finset.range (d+1), a d k
  have hi : Integrable (F d) Measure.count :=
    integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun k => norm_nonneg _) (hF d) hg)
  rw [integral_countable hi]
  simp [measureReal_def]
  rw [tsum_eq_sum (f := F d) (s := Finset.range (d+1)) (fun k hk => ite_eq_right hk)]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left hk

/-- Both endpoints converge when the same summable bound controls every order. -/
theorem tends_series {f : ℕ → ℕ → Box} {x g : ℕ → ℝ} {s : ℝ}
    (h : ∀ k, Tends (fun d => f d k) (x k))
    (bound : ∀ d k, |((f d k).lo : ℝ)| ≤ g k ∧ |((f d k).hi : ℝ)| ≤ g k)
    (hs : HasSum x s) (hg : Summable g) :
    Tends (fun d => total (Finset.range (d+1)) (f d)) s := by
  simp only [Tends, total, Rat.cast_sum]
  exact ⟨tends_endpoint (a := fun d k => ((f d k).lo : ℝ))
           (fun k => (h k).1) (fun d k => (bound d k).1) hs hg,
         tends_endpoint (a := fun d k => ((f d k).hi : ℝ))
           (fun k => (h k).2) (fun d k => (bound d k).2) hs hg⟩

#check tends_series
#print axioms tends_series
end HilbertPolya.Spectral.GreedyCost.Box
