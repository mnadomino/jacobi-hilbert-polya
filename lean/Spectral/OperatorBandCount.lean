import Spectral.OperatorCutRank

set_option autoImplicit false
open Set spectrum
open scoped BigOperators

namespace HilbertPolya.Spectral.OperatorBandCount

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def above (T : H →L[ℂ] H) (r : ℝ) : Set ℂ :=
  {z | z ∈ spectrum ℂ T ∧ r < ‖z‖}

def onRadius (T : H →L[ℂ] H) (r : ℝ) : Set ℂ :=
  {z | z ∈ spectrum ℂ T ∧ ‖z‖ = r}

theorem above_finite {T : H →L[ℂ] H} (hc : IsCompactOperator T) {r : ℝ} (hr : 0 < r) :
    (above T r).Finite :=
  (OperatorEigenFinite.finite_spectrum_norm_ge T hc hr).subset fun _ h => ⟨h.1,h.2.le⟩

theorem onRadius_finite {T : H →L[ℂ] H} (hc : IsCompactOperator T) {r : ℝ} (hr : 0 < r) :
    (onRadius T r).Finite :=
  (OperatorEigenFinite.finite_spectrum_norm_ge T hc hr).subset fun _ h => ⟨h.1,h.2.ge⟩

omit [CompleteSpace H] in
theorem sum_band {T : H →L[ℂ] H} {a d c : ℝ} (ha : a < d) (hc : d < c)
    (hisol : ∀ z ∈ spectrum ℂ T, a ≤ ‖z‖ → ‖z‖ ≤ c → ‖z‖ = d)
    (hA : (above T a).Finite) (hC : (above T c).Finite) (hD : (onRadius T d).Finite)
    (w : ℂ → ℕ) :
    ∑ z ∈ hA.toFinset, w z = (∑ z ∈ hC.toFinset, w z) + ∑ z ∈ hD.toFinset, w z := by
  classical
  have heq : hA.toFinset = hC.toFinset ∪ hD.toFinset := by
    ext z
    simp only [Finite.mem_toFinset, Finset.mem_union, above, onRadius, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hza⟩
      by_cases h : c < ‖z‖
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,hisol z hz hza.le (le_of_not_gt h)⟩
    · rintro (⟨hz,hzc⟩ | ⟨hz,rfl⟩)
      · exact ⟨hz,(ha.trans hc).trans hzc⟩
      · exact ⟨hz,ha⟩
  have hdis : Disjoint hC.toFinset hD.toFinset := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have heC : z ∈ above T c := by simpa only [Finite.mem_toFinset] using hz
    have heD : z ∈ onRadius T d := by simpa only [Finite.mem_toFinset] using hz'
    have hh : c < ‖z‖ := heC.2
    rw [heD.2] at hh
    exact hc.not_ge hh.le
  rw [heq, Finset.sum_union hdis]

#print axioms above_finite
#print axioms onRadius_finite
#print axioms sum_band
end HilbertPolya.Spectral.OperatorBandCount