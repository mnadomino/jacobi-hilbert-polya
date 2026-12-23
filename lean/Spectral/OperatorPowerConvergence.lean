import Spectral.OperatorCutRadii
import Spectral.OperatorMeshTrace
import Spectral.OperatorPositiveLimit

set_option autoImplicit false
open Filter
open scoped Topology

namespace HilbertPolya.Spectral.OperatorPowerConvergence

open Translation Translation.OperatorApproximation PowerRoot
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {U : ι → H →L[ℂ] H} {T : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hU : Tendsto U l (𝓝 T)) (hUc : ∀ᶠ i in l, IsCompactOperator (U i))
    {k : ι → ℕ} (hk : Tendsto k l atTop) :
    ∃ B, Positive B ∧ IsCompactOperator B ∧
      Tendsto (fun n : ℕ => Ck (n+1) T) atTop (𝓝 B) ∧
      Tendsto (fun i => Ck (k i) (U i)) l (𝓝 B) := by
  obtain ⟨B, href, hB⟩ := OperatorMesh.powers_limit_of_dense hc hU hUc hk
    (fun _ _ h => OperatorCutRadii.exists_admissible T hc h)
  obtain ⟨hp, hBc⟩ := OperatorPositiveLimit.compact_positive_limit href
    (Eventually.of_forall fun n => Ck_positive (n+1) T)
    (Eventually.of_forall fun n => Ck_compact (Nat.succ_pos n) hc)
  exact ⟨B, hp, hBc, href, hB⟩

theorem joint_trace (S : ℕ → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hT : Summable (singular T)) (hs : ∀ n, Summable (singular (S n - T)))
    (ht : Tendsto (fun n => traceSum (S n - T)) atTop (𝓝 0)) :
    ∃ B, Positive B ∧ IsCompactOperator B ∧
      Tendsto (fun n : ℕ => Ck (n+1) T) atTop (𝓝 B) ∧
      Tendsto (fun p : ℕ × ℕ => Ck (p.2+1) (S p.1)) (atTop ×ˢ atTop) (𝓝 B) ∧
      (∀ n k : ℕ, Summable (singular (Ck (k+1) (S n)-B))) ∧
      Tendsto (fun p : ℕ × ℕ => traceSum (Ck (p.2+1) (S p.1)-B))
        (atTop ×ˢ atTop) (𝓝 0) := by
  have hc := OperatorMeshTrace.compact_of_trace T hT
  obtain ⟨B, href, hB, hsum, htr⟩ := OperatorMeshTrace.joint_trace_of_dense S T hT hs ht
    (fun _ _ h => OperatorCutRadii.exists_admissible T hc h)
  obtain ⟨hp, hBc⟩ := OperatorPositiveLimit.compact_positive_limit href
    (Eventually.of_forall fun n => Ck_positive (n+1) T)
    (Eventually.of_forall fun n => Ck_compact (Nat.succ_pos n) hc)
  exact ⟨B, hp, hBc, href, hB, hsum, htr⟩

theorem trace_along (S : ℕ → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hT : Summable (singular T)) (hs : ∀ n, Summable (singular (S n - T)))
    (ht : Tendsto (fun n => traceSum (S n - T)) atTop (𝓝 0)) :
    ∃ B, Positive B ∧ IsCompactOperator B ∧
      Tendsto (fun n : ℕ => Ck (n+1) T) atTop (𝓝 B) ∧
      ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
        Tendsto (fun n => traceSum (Ck (k n) (S n)-B)) atTop (𝓝 0) := by
  obtain ⟨B, hp, hc, href, _, _, htr⟩ := joint_trace S T hT hs ht
  refine ⟨B, hp, hc, href, fun k hk => ?_⟩
  have hk' : Tendsto (fun n => k n - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hk
  apply (htr.comp (tendsto_id.prodMk hk')).congr'
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
  show traceSum (Ck (k n - 1 + 1) (S n) - B) = traceSum (Ck (k n) (S n) - B)
  rw [Nat.sub_add_cancel hn]

#print axioms norm_limit
#print axioms joint_trace
#print axioms trace_along
end HilbertPolya.Spectral.OperatorPowerConvergence