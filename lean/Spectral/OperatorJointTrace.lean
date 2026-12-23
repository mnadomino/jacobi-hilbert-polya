import Spectral.OperatorApproximation
import Spectral.OperatorPowerRoot

/-! Upgrade a joint norm limit to a joint trace-sum limit using uniform tails. -/
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.OperatorJointTrace

open Filter Finset OperatorApproximation OperatorTraceTail
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Uniform tails and a rectangular norm limit give a rectangular trace
limit. Summability is asserted separately from convergence of the sum. -/
theorem trace_of_uniform_tail (V : ℕ × ℕ → H →L[ℂ] H) (B : H →L[ℂ] H)
    (htail : UniformTail (fun p => singular (V p)))
    (hnorm : Tendsto V (atTop ×ˢ atTop) (𝓝 B)) :
    (∀ p, Summable (singular (V p - B))) ∧
      Tendsto (fun p => traceSum (V p - B)) (atTop ×ˢ atTop) (𝓝 0) := by
  have hdiag : Tendsto (fun n : ℕ => (n, n)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_id
  have hcoord (i : ℕ) :
      Tendsto (fun n : ℕ => singular (V (n,n)) i) atTop (𝓝 (singular B i)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hnorm.comp hdiag) ε hε] with n hn
    rw [Real.dist_eq]
    exact (singular_dist_le_norm (V (n,n)) B i).trans_lt (by simpa [dist_eq_norm] using hn)
  have hb := limit_tail htail (fun n : ℕ => (n,n)) (singular B) hcoord
  have hd := difference_tails htail hb (fun p => singular_nonneg (V p)) (singular_nonneg B)
    (fun p => singular (V p-B)) (fun p => singular_nonneg (V p-B))
    (fun p => singular_antitone (V p-B)) (fun p => difference_two (V p) B)
  obtain ⟨hs, hsmall⟩ := uniform_infinite_tails (fun p => singular_nonneg (V p-B)) hd
  refine ⟨hs, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := hsmall (ε/2) (by positivity)
  have hδ : 0 < ε / (2 * ((m : ℝ) + 1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hnorm _ hδ] with p hp
  have hp' : ‖V p - B‖ < ε / (2 * ((m : ℝ) + 1)) := by simpa [dist_eq_norm] using hp
  have hhead : (∑ i ∈ range m, singular (V p-B) i) ≤ (m : ℝ) * ‖V p-B‖ := by
    simpa using sum_le_sum (s := range m) (fun i _ => singular_le_norm (V p-B) i)
  have hbound : (m : ℝ) * ‖V p-B‖ < ε/2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * ((m : ℝ) + 1) by positivity)).mp hp'
    nlinarith [norm_nonneg (V p-B)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (traceSum_nonneg _), traceSum,
    ← (hs p).sum_add_tsum_nat_add m]
  linarith [hm p]

/-- Joint trace convergence of the normalized powers, conditional on the
joint norm limit and the uniform tails over all positive powers. The
second index is shifted by one to range over exactly the positive powers. -/
theorem Ck_trace_of_uniform_tail [CompleteSpace H] (S : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H)
    (htail : UniformTail (fun p : ℕ × ℕ => singular (PowerRoot.Ck (p.2+1) (S p.1))))
    (hnorm : Tendsto (fun p : ℕ × ℕ => PowerRoot.Ck (p.2+1) (S p.1))
      (atTop ×ˢ atTop) (𝓝 B)) :
    (∀ n k : ℕ, Summable (singular (PowerRoot.Ck (k+1) (S n)-B))) ∧
      Tendsto (fun p : ℕ × ℕ => traceSum (PowerRoot.Ck (p.2+1) (S p.1)-B))
        (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨hs, hlim⟩ := trace_of_uniform_tail _ B htail hnorm
  exact ⟨fun n k => hs (n,k), hlim⟩

#check trace_of_uniform_tail
#check Ck_trace_of_uniform_tail
#print axioms trace_of_uniform_tail
#print axioms Ck_trace_of_uniform_tail

end HilbertPolya.Spectral.Translation.OperatorJointTrace
