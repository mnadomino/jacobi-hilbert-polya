import Spectral.OperatorMesh
import Spectral.OperatorPowerTail

set_option autoImplicit false
open Filter Metric spectrum
open scoped Topology

namespace HilbertPolya.Spectral.OperatorMeshTrace

open Translation Translation.OperatorApproximation PowerRoot
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem compact_of_trace (T : H →L[ℂ] H) (hT : Summable (singular T)) :
    IsCompactOperator T := by
  apply (isClosed_setOfPred_isCompactOperator (σ₁₂ := RingHom.id ℂ)).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨r, B, hr, hs, he⟩ := OperatorMinMax.finite_rank_trace_approx T hT hε
  refine ⟨B, ?_, ?_⟩
  · let R := B.toLinearMap.range
    let : FiniteDimensional ℂ R :=
      Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0)
    let D : H →L[ℂ] R := B.codRestrict R (fun x => ⟨x, rfl⟩)
    exact (isCompactOperator_of_locallyCompactSpace_dom D).clm_comp R.subtypeL
  · rw [dist_eq_norm]
    exact (norm_le_traceSum _ hs).trans_lt he

/-- With admissible cut radii, trace-class input approximation gives joint trace convergence
to the canonical limit of the reference powers. -/
theorem joint_trace_of_dense (S : ℕ → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hT : Summable (singular T)) (hs : ∀ n, Summable (singular (S n - T)))
    (ht : Tendsto (fun n => traceSum (S n - T)) atTop (𝓝 0))
    (hd : ∀ a b : ℝ, a < b → ∃ r ∈ Set.Ioo a b, sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    ∃ B, Tendsto (fun n : ℕ => Ck (n+1) T) atTop (𝓝 B) ∧
      Tendsto (fun p : ℕ × ℕ => Ck (p.2+1) (S p.1)) (atTop ×ˢ atTop) (𝓝 B) ∧
      (∀ n k : ℕ, Summable (singular (Ck (k+1) (S n)-B))) ∧
      Tendsto (fun p : ℕ × ℕ => traceSum (Ck (p.2+1) (S p.1)-B))
        (atTop ×ˢ atTop) (𝓝 0) := by
  have hSn : Tendsto S atTop (𝓝 T) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => norm_le_traceSum _ (hs n)) ht
  have hU := hSn.comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℕ)))
  obtain ⟨hS, _⟩ := input_trace_bound S T hT hs ht
  have hk : Tendsto (fun p : ℕ × ℕ => p.2 + 1) (atTop ×ˢ atTop) atTop :=
    tendsto_atTop_mono (fun p => Nat.le_succ p.2) tendsto_snd
  obtain ⟨B, href, hB⟩ := OperatorMesh.powers_limit_of_dense (compact_of_trace T hT)
    hU (Eventually.of_forall fun p => compact_of_trace (S p.1) (hS p.1)) hk hd
  exact ⟨B, href, hB, OperatorPowerTail.joint_trace S T B hT hs ht hB⟩

#print axioms compact_of_trace
#print axioms joint_trace_of_dense
end HilbertPolya.Spectral.OperatorMeshTrace