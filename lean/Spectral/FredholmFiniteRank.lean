import Spectral.FredholmCarrier
import Spectral.FredholmDifference
import Spectral.OperatorPowerRoot

/-! The finite-dimensional determinant bound on a common finite-rank carrier. -/
noncomputable section
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.FredholmFiniteRank

open OperatorApproximation OperatorVolume FredholmDifference
open FredholmCarrier ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def restrictRange (U : Submodule ℂ H) (F : H →L[ℂ] H)
    (h : F.toLinearMap.range ≤ U) : U →L[ℂ] U :=
  (F ∘L U.subtypeL).codRestrict U fun v => h (LinearMap.mem_range_self F.toLinearMap v.val)

private theorem singular_restrictRange_le (U : Submodule ℂ H) [CompleteSpace U]
    (F : H →L[ℂ] H) (h : F.toLinearMap.range ≤ U) (i : ℕ) :
    singular (restrictRange U F h) i ≤ singular F i := by
  have he : restrictRange U F h = U.orthogonalProjectionOnto ∘L F ∘L U.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    change (⟨F x, _⟩ : U) = U.orthogonalProjectionOnto (F x)
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
  rw [he]
  exact singular_contract F U.subtypeL U.orthogonalProjectionOnto
    (U.subtypeL.opNorm_le_bound zero_le_one fun x => by simp)
    U.orthogonalProjectionOnto_norm_le i

private theorem restrictRange_trace (U : Submodule ℂ H) [CompleteSpace U]
    (F : H →L[ℂ] H) (h : F.toLinearMap.range ≤ U) (hF : Summable (singular F)) :
    Summable (singular (restrictRange U F h)) ∧
      traceSum (restrictRange U F h) ≤ traceSum F := by
  have hs := Summable.of_nonneg_of_le (singular_nonneg _)
    (singular_restrictRange_le U F h) hF
  exact ⟨hs, hs.tsum_le_tsum (singular_restrictRange_le U F h) hF⟩

theorem finite_det_difference_le (F G : H →L[ℂ] H)
    [FiniteDimensional ℂ F.toLinearMap.range] [FiniteDimensional ℂ G.toLinearMap.range]
    (hF : Summable (singular F)) (hG : Summable (singular G)) {R : ℝ} (hR : 1 < R) :
    ‖finiteDet (F + G).toLinearMap 1 - finiteDet F.toLinearMap 1‖ ≤
      (2 * Real.exp (2 * (traceSum F + R * traceSum G))) / R := by
  let U := F.toLinearMap.range ⊔ G.toLinearMap.range
  let _ : FiniteDimensional ℂ U := Submodule.finiteDimensional_sup _ _
  let _ : CompleteSpace U := FiniteDimensional.complete ℂ U
  have hf : F.toLinearMap.range ≤ U := le_sup_left
  have hg : G.toLinearMap.range ≤ U := le_sup_right
  have hfg : (F + G).toLinearMap.range ≤ U := by
    rintro _ ⟨x, rfl⟩
    exact U.add_mem (hf (LinearMap.mem_range_self F.toLinearMap x))
      (hg (LinearMap.mem_range_self G.toLinearMap x))
  let f := restrictRange U F hf
  let g := restrictRange U G hg
  have hf' : affine F.toLinearMap hf 1 = (1 + f).toLinearMap := by
    ext x
    simp [f, restrictRange]
  have hfg' : affine (F + G).toLinearMap hfg 1 = (1 + f + g).toLinearMap := by
    ext x
    simp [f, g, restrictRange, add_assoc]
  rw [finiteDet_eq_carrier _ hfg, finiteDet_eq_carrier _ hf, hf', hfg']
  obtain ⟨hsf, htf⟩ := restrictRange_trace U F hf hF
  obtain ⟨hsg, htg⟩ := restrictRange_trace U G hg hG
  refine (norm_det_difference_le f g hsf hsg hR).trans ?_
  have hr : 0 ≤ R := by linarith
  gcongr

#print axioms finite_det_difference_le

end HilbertPolya.Spectral.Translation.FredholmFiniteRank
