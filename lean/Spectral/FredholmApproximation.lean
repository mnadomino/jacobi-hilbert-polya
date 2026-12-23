import Spectral.FredholmTransfer

/-! The finite-rank determinant limit is independent of the trace approximation. -/
noncomputable section
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.FredholmApproximation

open Filter Metric OperatorApproximation FredholmGrowth FredholmTransfer
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Approximates (S : ℕ → H →L[ℂ] H) (A : H →L[ℂ] H) : Prop :=
  (∀ n, Summable (singular (S n - A))) ∧
    Tendsto (fun n => traceSum (S n - A)) atTop (𝓝 0)

private theorem difference_control {S T : ℕ → H →L[ℂ] H} {A : H →L[ℂ] H}
    (hS : Approximates S A) (hT : Approximates T A) :
    (∀ n, Summable (singular (T n - S n))) ∧
      Tendsto (fun n => traceSum (T n - S n)) atTop (𝓝 0) := by
  have hs (n : ℕ) : Summable (singular (A - S n)) := by
    rw [← neg_sub, show singular (-(S n - A)) = singular (S n - A) from
      funext (singular_neg _)]
    exact hS.1 n
  have he (n : ℕ) : (T n - A) + (A - S n) = T n - S n := by abel
  have hb (n : ℕ) := traceSum_add_le (T n - A) (A - S n) (hT.1 n) (hs n)
  refine ⟨fun n => he n ▸ (hb n).1, ?_⟩
  have hb' (n : ℕ) : traceSum (T n - S n) ≤
      2 * (traceSum (T n - A) + traceSum (S n - A)) := by
    have ha : traceSum (A - S n) = traceSum (S n - A) := by
      unfold traceSum
      rw [← neg_sub]
      simp only [singular_neg]
    simpa only [he n, ha] using (hb n).2
  have htop : Tendsto (fun n => 2 * (traceSum (T n - A) + traceSum (S n - A)))
      atTop (𝓝 0) := by simpa using (hT.2.add hS.2).const_mul (2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun n => traceSum_nonneg (T n - S n)) hb'

theorem transfer {A : H →L[ℂ] H} {S T : ℕ → H →L[ℂ] H}
    [∀ n, FiniteDimensional ℂ (S n).toLinearMap.range]
    [∀ n, FiniteDimensional ℂ (T n).toLinearMap.range]
    (ha : Summable (singular A)) (hS : Approximates S A) (hT : Approximates T A)
    {d : ℂ → ℂ} (hd : TendstoLocallyUniformly (fun n => detAt (S n)) d atTop) :
    TendstoLocallyUniformly (fun n => detAt (T n)) d atTop := by
  obtain ⟨hs, C, hC⟩ := input_trace_bound S A ha hS.1 hS.2
  obtain ⟨hsub, ht⟩ := difference_control hS hT
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  have hSK := tendstoLocallyUniformly_iff_forall_isCompact.mp hd K hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hSK (ε / 2) (by positivity),
    eventually_detAt_close S T hs hsub hC ht r (show 0 < ε / 2 by positivity)]
    with n hn hclose z hz
  have h₁ := hn z hz
  have h₂ := hclose z (mem_closedBall_zero_iff.mpr (hr z hz))
  have he := dist_triangle (d z) (detAt (S n) z) (detAt (T n) z)
  rw [dist_comm (detAt (S n) z) (detAt (T n) z), dist_eq_norm (detAt (T n) z)] at he
  linarith only [h₁, h₂, he]

/-- The stated function is the common limit for all finite-rank trace approximations.
The existential clause ensures that the asserted limit is witnessed. -/
def FredholmDet (A : H →L[ℂ] H) (d : ℂ → ℂ) : Prop :=
  (∃ (S : ℕ → H →L[ℂ] H) (_ : ∀ n, FiniteDimensional ℂ (S n).toLinearMap.range),
    Approximates S A ∧ TendstoLocallyUniformly (fun n => detAt (S n)) d atTop) ∧
  ∀ (T : ℕ → H →L[ℂ] H) [∀ n, FiniteDimensional ℂ (T n).toLinearMap.range],
    Approximates T A → TendstoLocallyUniformly (fun n => detAt (T n)) d atTop

theorem of_reference {A : H →L[ℂ] H} (ha : Summable (singular A))
    (S : ℕ → H →L[ℂ] H) [∀ n, FiniteDimensional ℂ (S n).toLinearMap.range]
    (hS : Approximates S A) {d : ℂ → ℂ}
    (hd : TendstoLocallyUniformly (fun n => detAt (S n)) d atTop) : FredholmDet A d :=
  ⟨⟨S, inferInstance, hS, hd⟩, fun _ _ hT => transfer ha hS hT hd⟩

#print axioms transfer
#print axioms of_reference

end HilbertPolya.Spectral.Translation.FredholmApproximation
