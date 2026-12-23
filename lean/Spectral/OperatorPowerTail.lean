import Spectral.OperatorExterior
import Spectral.OperatorAttainingFrame

/-! Uniform trace tails of the normalized operator powers. -/
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.OperatorPowerTail

open Finset Filter OperatorApproximation OperatorExterior OperatorAttainingFrame OperatorTraceTail
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The singular prefix of an ordinary power is bounded by the same prefix
of the original operator raised to that power. -/
theorem prefix_le (T : H →L[ℂ] H) (hT : Summable (singular T)) (m : ℕ)
    {k : ℕ} (hk : 0 < k) :
    (∏ i ∈ range m, singular (T^k) i) ≤ (∏ i ∈ range m, singular T i)^k := by
  refine trace_prefix_of_finite T hT m k hk ?_
  intro U _ A
  let _ : CompleteSpace U := FiniteDimensional.complete ℂ U
  exact prefix_of_attainment A m k (attaining_frame (A^k))

/-- The manuscript tail bound holds for every positive power with the same
right-hand side, and each normalized power is trace class. -/
theorem trace_tail (T : H →L[ℂ] H) (hT : Summable (singular T))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Summable (singular (PowerRoot.Ck k T)) ∧
      (∑' j, singular (PowerRoot.Ck k T) (j+m)) ≤
        Real.exp 1 / (m : ℝ) * (∑ i ∈ range m, ((i : ℝ)+1) * singular T i) +
        2 * Real.exp 1 * (∑' j, singular T (j+m)) :=
  power_tail_of_prefix T hT hm hk (fun l => prefix_le T hT l hk)

/-- For inputs converging in trace sum, the full positive-power family has
uniform tails. A joint operator-norm limit then implies joint trace-sum convergence. -/
theorem joint_trace (S : ℕ → H →L[ℂ] H) (T B : H →L[ℂ] H)
    (hT : Summable (singular T)) (hs : ∀ n, Summable (singular (S n-T)))
    (ht : Tendsto (fun n => traceSum (S n-T)) atTop (𝓝 0))
    (hnorm : Tendsto (fun p : ℕ × ℕ => PowerRoot.Ck (p.2+1) (S p.1))
      (atTop ×ˢ atTop) (𝓝 B)) :
    (∀ n k : ℕ, Summable (singular (PowerRoot.Ck (k+1) (S n)-B))) ∧
      Tendsto (fun p : ℕ × ℕ => traceSum (PowerRoot.Ck (p.2+1) (S p.1)-B))
        (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨hS, _⟩ := input_trace_bound S T hT hs ht
  apply OperatorJointTrace.Ck_trace_of_uniform_tail S B ?_ hnorm
  exact uniform_powers_of_prefix S T hT hs ht (fun n _ hk m => prefix_le (S n) (hS n) m hk)

#print axioms prefix_le
#print axioms trace_tail
#print axioms joint_trace

end HilbertPolya.Spectral.Translation.OperatorPowerTail
