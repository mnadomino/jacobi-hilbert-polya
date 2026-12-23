import Spectral.OperatorEigenFinite
import Spectral.OperatorRadiusDense

set_option autoImplicit false
open Set Metric spectrum

namespace HilbertPolya.Spectral.OperatorCutRadii

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectrum_countable (T : H →L[ℂ] H) (hc : IsCompactOperator T) :
    (spectrum ℂ T).Countable := by
  let F (n : ℕ) := {z : ℂ | z ∈ spectrum ℂ T ∧ 1 / ((n : ℝ) + 1) ≤ ‖z‖}
  have hF (n : ℕ) : (F n).Finite :=
    OperatorEigenFinite.finite_spectrum_norm_ge T hc (by positivity)
  apply ((Set.countable_iUnion fun n => (hF n).countable).union (Set.countable_singleton 0)).mono
  intro z hz
  by_cases h : z = 0
  · exact Or.inr h
  · refine Or.inl (Set.mem_iUnion.mpr ?_)
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr h
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖⁻¹
    refine ⟨n, hz, ?_⟩
    calc
      1 / ((n : ℝ) + 1) ≤ 1 / ‖z‖⁻¹ :=
        one_div_le_one_div_of_le (inv_pos.mpr hnorm) (by linarith)
      _ = ‖z‖ := by simp

theorem exists_admissible (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, sphere (0 : ℂ) r ⊆ resolventSet ℂ T := by
  obtain ⟨r, hr, hn⟩ := OperatorRadiusDense.radius_of_countable T (spectrum_countable T hc) hab
  refine ⟨r, hr, ?_⟩
  intro z hz
  have hzr : ‖z‖ = r := by simpa only [mem_sphere, dist_zero_right] using hz
  by_contra h
  exact hn z h hzr

#print axioms spectrum_countable
#print axioms exists_admissible
end HilbertPolya.Spectral.OperatorCutRadii