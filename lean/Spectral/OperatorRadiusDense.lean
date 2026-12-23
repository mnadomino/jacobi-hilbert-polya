import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Module.Connected

open Set

namespace OperatorRadiusDense

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem radius_of_countable (T : H →L[ℂ] H)
    (hc : (spectrum ℂ T).Countable) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, ∀ z ∈ spectrum ℂ T, ‖z‖ ≠ r := by
  have hcount : ((fun z : ℂ => ‖z‖) '' spectrum ℂ T).Countable := hc.image _
  obtain ⟨r, hr, hout⟩ := (hcount.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hab)
  refine ⟨r, hr, ?_⟩
  intro z hz heq
  exact hout ⟨z, hz, heq⟩

theorem spectral_eigenvalue (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    {z : ℂ} (hz : z ≠ 0) (hs : z ∈ spectrum ℂ T) :
    Module.End.HasEigenvalue (T : Module.End ℂ H) z :=
  (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hc hz).2 hs

theorem radius_of_countable_eigenvalues (T : H →L[ℂ] H)
    (hc : IsCompactOperator T)
    (he : {z : ℂ | Module.End.HasEigenvalue (T : Module.End ℂ H) z}.Countable)
    {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, ∀ z ∈ spectrum ℂ T, ‖z‖ ≠ r := by
  apply radius_of_countable T _ hab
  apply (he.union (Set.countable_singleton 0)).mono
  intro z hz
  by_cases h : z = 0
  · exact Or.inr h
  · exact Or.inl (spectral_eigenvalue T hc h hz)

#print axioms OperatorRadiusDense.radius_of_countable_eigenvalues
#print axioms OperatorRadiusDense.radius_of_countable
#print axioms OperatorRadiusDense.spectral_eigenvalue
end OperatorRadiusDense
