import Spectral.FredholmFiniteRank

/-! Uniform agreement of the finite determinants of trace-close approximations. -/
noncomputable section
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.FredholmTransfer

open Filter Metric OperatorApproximation FredholmGrowth FredholmFiniteRank FredholmCarrier
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem finite_range_smul (c : ℂ) (F : H →L[ℂ] H)
    [FiniteDimensional ℂ F.toLinearMap.range] :
    FiniteDimensional ℂ (c • F).toLinearMap.range := by
  apply Submodule.finiteDimensional_of_le (S₂ := F.toLinearMap.range)
  rintro _ ⟨x, rfl⟩
  exact Submodule.smul_mem _ c (LinearMap.mem_range_self F.toLinearMap x)

private theorem finite_range_sub (F G : H →L[ℂ] H)
    [FiniteDimensional ℂ F.toLinearMap.range] [FiniteDimensional ℂ G.toLinearMap.range] :
    FiniteDimensional ℂ (F - G).toLinearMap.range := by
  let U := F.toLinearMap.range ⊔ G.toLinearMap.range
  let _ : FiniteDimensional ℂ U := Submodule.finiteDimensional_sup _ _
  have hF : F.toLinearMap.range ≤ U := le_sup_left
  have hG : G.toLinearMap.range ≤ U := le_sup_right
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  rintro _ ⟨x, rfl⟩
  exact U.sub_mem (hF (LinearMap.mem_range_self F.toLinearMap x))
    (hG (LinearMap.mem_range_self G.toLinearMap x))

def detAt (F : H →L[ℂ] H) (z : ℂ) : ℂ :=
  finiteDet ((-z ^ 2) • F).toLinearMap 1

theorem norm_detAt_sub_le (F G : H →L[ℂ] H)
    [FiniteDimensional ℂ F.toLinearMap.range] [FiniteDimensional ℂ G.toLinearMap.range]
    (hF : Summable (singular F)) (hsub : Summable (singular (G - F)))
    (z : ℂ) {R : ℝ} (hR : 1 < R) :
    ‖detAt G z - detAt F z‖ ≤
      (2 * Real.exp (2 * (‖z‖ ^ 2 * traceSum F + R * (‖z‖ ^ 2 * traceSum (G - F))))) / R := by
  let c := -z ^ 2
  let _ := finite_range_smul c F
  let _ := finite_range_sub G F
  let _ := finite_range_smul c (G - F)
  obtain ⟨hf, hb⟩ := traceSum_smul_le c F hF
  obtain ⟨hg, hc⟩ := traceSum_smul_le c (G - F) hsub
  have h := finite_det_difference_le (c • F) (c • (G - F)) hf hg hR
  rw [← smul_add, add_sub_cancel] at h
  apply h.trans
  have he : ‖c‖ = ‖z‖ ^ 2 := by simp [c]
  rw [he] at hb hc
  have hr : 0 ≤ R := by linarith
  gcongr

theorem eventually_detAt_close (S T : ℕ → H →L[ℂ] H)
    [∀ n, FiniteDimensional ℂ (S n).toLinearMap.range]
    [∀ n, FiniteDimensional ℂ (T n).toLinearMap.range]
    (hS : ∀ n, Summable (singular (S n)))
    (hsub : ∀ n, Summable (singular (T n - S n)))
    {C : ℝ} (hC : ∀ n, traceSum (S n) ≤ C)
    (ht : Tendsto (fun n => traceSum (T n - S n)) atTop (𝓝 0))
    (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r, ‖detAt (T n) z - detAt (S n) z‖ < ε := by
  let K := 1 + r ^ 2
  let D := 2 * Real.exp (2 * (K * C + 1))
  let R := 2 + D / ε
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hR : 1 < R := by dsimp [R]; linarith [div_pos hD hε]
  have hR0 : 0 < R := by linarith
  have hsmall : D / R < ε := by
    apply (div_lt_iff₀ hR0).2
    dsimp [R]
    have he : ε * (D / ε) = D := by field_simp
    rw [mul_add, he]
    linarith
  have hC0 : 0 ≤ C := (traceSum_nonneg (S 0)).trans (hC 0)
  filter_upwards [ht.eventually_lt_const (show 0 < 1 / (R * K) by positivity)] with n hn z hz
  have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hzK : ‖z‖ ^ 2 ≤ K := by
    have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzr 2
    dsimp [K]
    linarith only [hsq]
  have hb := mul_le_mul hzK (hC n) (traceSum_nonneg _) hK.le
  have hδ : R * (‖z‖ ^ 2 * traceSum (T n - S n)) ≤ 1 := by
    have hd := (lt_div_iff₀ (mul_pos hR0 hK)).mp hn
    calc
      _ ≤ R * (K * traceSum (T n - S n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzK (traceSum_nonneg _)) hR0.le
      _ = traceSum (T n - S n) * (R * K) := by ring
      _ ≤ 1 := hd.le
  refine ((norm_detAt_sub_le (S n) (T n) (hS n) (hsub n) z hR).trans ?_).trans_lt hsmall
  dsimp only [D]
  gcongr

#print axioms norm_detAt_sub_le
#print axioms eventually_detAt_close

end HilbertPolya.Spectral.Translation.FredholmTransfer
