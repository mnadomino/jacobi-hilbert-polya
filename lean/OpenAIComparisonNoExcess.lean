import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Statement

/-! Combine the upstream comparison hypotheses before zero exclusion.
Follow `Comparison/CriticalLine.lean` at OpenAI math
`0a7d702ba75db81ba09de7600adeefcd637588c1`, stopping at the prime statement.
-/

namespace HilbertPolya.OpenAIComparison

open Filter NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

theorem eventually_no_excess (upper : ArithmeticBound) (lower : GainLowerBound)
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (density : Chebotarev K)
    (q : DigitPrime K) (hq : 1000000 ≤ q.q) (params : ScaleParams) (g : Gal(K/ℚ)) :
    ∀ᶠ s in Scale.large q.q params, ¬ s.Excess g := by
  obtain ⟨H, J, cap⟩ := upper K density q
  obtain ⟨C, examples⟩ := lower K q hq params H J
  obtain ⟨B, bounded⟩ := cap params g C
  obtain ⟨R, hR⟩ := exists_gt B
  filter_upwards [examples R, bounded] with s exampleData hbound hExcess
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, adm, gain_ge⟩ := exampleData
  exact hR.not_ge (gain_ge.trans (hbound hExcess adm))

end HilbertPolya.OpenAIComparison

#print axioms HilbertPolya.OpenAIComparison.eventually_no_excess
