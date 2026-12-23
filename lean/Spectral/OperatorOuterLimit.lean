import Spectral.OperatorPowerLimits
import Spectral.OperatorPowerConvergence

set_option autoImplicit false
open Filter
open scoped Topology

namespace HilbertPolya.Spectral.Translation.OperatorOuterLimit

open OperatorSection OperatorEven OperatorApproximation
open PowerRoot ContinuousLinearMap OperatorKernelInv

theorem outer_limit (S : ℕ → Submodule ℂ E) [∀ n, FiniteDimensional ℂ (S n)]
    (hl : ∀ x, Tendsto (fun n => (S n).starProjection x) atTop (𝓝 x)) :
    ∃ L : E →L[ℂ] E, Positive L ∧ IsCompactOperator L ∧
      Tendsto (fun n : ℕ => Ck (n+1) B) atTop (𝓝 L) ∧
      Tendsto (fun p : ℕ × ℕ => traceSum (Ck p.2 (OperatorPowerLimits.compressed (S p.1)) - L))
        (Filter.comap (fun p : ℕ × ℕ => min p.1 p.2) atTop) (𝓝 0) := by
  obtain ⟨hs, ht⟩ := OperatorSections.convergence S hl
  obtain ⟨L, hp, hc, href, _, _, htrace⟩ :=
    OperatorPowerConvergence.joint_trace (OperatorSections.sectionOp S) B
      OperatorSections.arithmetic_trace hs ht
  let l : Filter (ℕ × ℕ) := Filter.comap (fun p : ℕ × ℕ => min p.1 p.2) atTop
  have hm : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) l atTop := tendsto_comap
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) l atTop :=
    tendsto_atTop_mono (fun _ => min_le_left _ _) hm
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) l atTop :=
    tendsto_atTop_mono (fun _ => min_le_right _ _) hm
  refine ⟨L, hp, hc, href, ?_⟩
  apply (htrace.comp (h₁.prodMk ((tendsto_sub_atTop_nat 1).comp h₂))).congr'
  filter_upwards [h₂.eventually (eventually_ge_atTop 1)] with p hp
  change traceSum (Ck (p.2 - 1 + 1) (OperatorSections.sectionOp S p.1) - L) = _
  rw [Nat.sub_add_cancel hp]
  rfl

#print axioms outer_limit
end HilbertPolya.Spectral.Translation.OperatorOuterLimit