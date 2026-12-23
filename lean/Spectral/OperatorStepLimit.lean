import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Filter
open scoped Topology

namespace HilbertPolya.Spectral.OperatorStepLimit

theorem step_limit {ι X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (l : Filter ι) [NeBot l] (f : ι → X) (g : ℕ → ι → X)
    (q : ℕ → X) (ε : ℕ → ℝ)
    (hg : ∀ n, Tendsto (g n) l (𝓝 (q n)))
    (he : ∀ n, ∀ᶠ i in l, dist (f i) (g n i) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    CauchySeq q ∧ ∃ B, Tendsto q atTop (𝓝 B) ∧ Tendsto f l (𝓝 B) := by
  have hdist (n m : ℕ) : dist (q n) (q m) ≤ ε n + ε m := by
    apply le_of_tendsto ((hg n).dist (hg m))
    filter_upwards [he n, he m] with i hn hm
    have ht := dist_triangle (g n i) (f i) (g m i)
    rw [dist_comm (g n i) (f i)] at ht
    linarith
  have hc : CauchySeq q := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    have hh : ∀ᶠ n in atTop, ε n < δ / 2 :=
      hε.eventually (eventually_lt_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hh
    refine ⟨N, ?_⟩
    intro n hn m hm
    have := hdist n m
    have hn' := hN n hn
    have hm' := hN m hm
    linarith
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨hc, B, hB, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have h1 : ∀ᶠ n in atTop, ε n < δ / 3 :=
    hε.eventually (eventually_lt_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, dist (q n) B < δ / 3 :=
    (Metric.tendsto_nhds.mp hB) _ (by linarith)
  obtain ⟨n, hn, hn'⟩ := (h1.and h2).exists
  have h3 : ∀ᶠ i in l, dist (g n i) (q n) < δ / 3 :=
    (Metric.tendsto_nhds.mp (hg n)) _ (by linarith)
  filter_upwards [he n, h3] with i hi hi'
  have ht := dist_triangle (f i) (g n i) B
  have ht' := dist_triangle (g n i) (q n) B
  linarith

#print axioms step_limit
end HilbertPolya.Spectral.OperatorStepLimit
