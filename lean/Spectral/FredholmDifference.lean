import Spectral.FredholmGrowth
import Mathlib.Analysis.Complex.Schwarz

/-! A dimension-free determinant difference estimate from the Schwarz lemma. -/
noncomputable section
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.FredholmDifference

open OperatorApproximation FredholmGrowth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private theorem det_line_differentiable (F G : H →L[ℂ] H) :
    Differentiable ℂ fun w : ℂ => (1 + F + w • G).toLinearMap.det := by
  classical
  let b := Module.finBasis ℂ H
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_mul
  apply Differentiable.fun_finsetProd
  intro i _
  have hmat (w : ℂ) :
      LinearMap.toMatrix b b (1 + F + w • G).toLinearMap (σ i) i =
        LinearMap.toMatrix b b (1 + F).toLinearMap (σ i) i +
          w * LinearMap.toMatrix b b G.toLinearMap (σ i) i := by
    change LinearMap.toMatrix b b
      ((1 + F).toLinearMap + w • G.toLinearMap) (σ i) i = _
    simp
  simp_rw [hmat]
  fun_prop

theorem norm_det_difference_le (F G : H →L[ℂ] H) (hF : Summable (singular F))
    (hG : Summable (singular G)) {R : ℝ} (hR : 1 < R) :
    ‖(1 + F + G).toLinearMap.det - (1 + F).toLinearMap.det‖ ≤
      (2 * Real.exp (2 * (traceSum F + R * traceSum G))) / R := by
  let M := Real.exp (2 * (traceSum F + R * traceSum G))
  let f : ℂ → ℂ := fun w => (1 + (F + w • G)).toLinearMap.det
  have hd : Differentiable ℂ f := by
    simpa only [f, add_assoc] using det_line_differentiable F G
  have hb (z : ℂ) (hz : ‖z‖ ≤ R) : ‖f z‖ ≤ M := by
    obtain ⟨hzg, hzg'⟩ := traceSum_smul_le z G hG
    obtain ⟨hs, hs'⟩ := traceSum_add_le F (z • G) hF hzg
    refine (norm_det_one_add_le (F + z • G) hs).trans (Real.exp_le_exp.mpr ?_)
    apply hs'.trans
    have hb' := mul_le_mul_of_nonneg_right hz (traceSum_nonneg G)
    linarith only [hzg', hb']
  have h0 : ‖f 0‖ ≤ M := hb 0 (by simpa using (show 0 ≤ R by linarith))
  have hm : Set.MapsTo f (Metric.ball (0 : ℂ) R) (Metric.closedBall (f 0) (2 * M)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have he := (norm_sub_le (f z) (f 0)).trans (add_le_add (hb z hz.le) h0)
    linarith only [he]
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hR
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hm h1
  simpa only [f, dist_eq_norm, sub_zero, norm_one, mul_one, one_smul, zero_smul,
    add_zero, ← add_assoc, M] using he

#print axioms norm_det_difference_le

end HilbertPolya.Spectral.Translation.FredholmDifference
