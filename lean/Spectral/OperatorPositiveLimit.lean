import Spectral.OperatorPowerRoot
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace OperatorPositiveLimit
open HilbertPolya.Spectral.PowerRoot
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} {l : Filter ι} [l.NeBot]

theorem positive_limit {F : ι → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hF : Tendsto F l (𝓝 T)) (hp : ∀ᶠ i in l, Positive (F i)) : Positive T := by
  constructor
  · change star T = T
    apply tendsto_nhds_unique hF.star
    apply hF.congr'
    filter_upwards [hp] with i hi
    exact hi.1.symm
  · intro x
    have hc : Continuous (fun A : H →L[ℂ] H => (⟪x, A x⟫_ℂ).re) := by
      exact Complex.continuous_re.comp (continuous_const.inner (continuous_id.clm_apply continuous_const))
    have ht := (hc.tendsto T).comp hF
    exact isClosed_Ici.mem_of_tendsto ht (hp.mono fun i hi => hi.2 x)

theorem compact_positive_limit {F : ι → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hF : Tendsto F l (𝓝 T))
    (hp : ∀ᶠ i in l, Positive (F i))
    (hc : ∀ᶠ i in l, IsCompactOperator (F i)) :
    Positive T ∧ IsCompactOperator T :=
  ⟨positive_limit hF hp, isCompactOperator_of_tendsto hF hc⟩

#print axioms OperatorPositiveLimit.positive_limit
#print axioms OperatorPositiveLimit.compact_positive_limit
end OperatorPositiveLimit
