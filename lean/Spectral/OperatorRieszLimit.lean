import Spectral.OperatorAnnulus
import Spectral.OperatorContours

open Filter Metric Set
open scoped Topology

namespace HilbertPolya.Spectral.OperatorRieszLimit
open spectrum

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H} {r : ℝ}

omit [CompleteSpace H] in
private theorem outer_eq (S : H →L[ℂ] H) :
    Contours.outer r S = Annulus.outside r S := rfl

theorem limit_rank (hc : IsCompactOperator T) (hr : 0 < r)
    (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T)
    {U : ℕ → H →L[ℂ] H} (hU : Tendsto U atTop (𝓝 T)) :
    Tendsto (fun n => Contours.outer r (U n)) atTop (𝓝 (Contours.outer r T)) ∧
    FiniteDimensional ℂ (Annulus.ran (Contours.outer r T)) ∧
    ∀ᶠ n in atTop, FiniteDimensional ℂ (Annulus.ran (Contours.outer r (U n))) ∧
      Module.finrank ℂ (Annulus.ran (Contours.outer r (U n))) =
        Module.finrank ℂ (Annulus.ran (Contours.outer r T)) := by
  have ht : IsCompactOperator (Annulus.outside (A := H →L[ℂ] H) r T) :=
    Contours.compact hr h hc
  have hp (S : H →L[ℂ] H) (hS : sphere (0 : ℂ) r ⊆ resolventSet ℂ S) :
      Annulus.outside (A := H →L[ℂ] H) r S * Annulus.outside r S = Annulus.outside r S :=
    Contours.idempotent hr hS
  simp only [outer_eq]
  exact ⟨Annulus.outside_limit hr h hU, Annulus.finite_of_compact_projection (hp T h) ht,
    hU.eventually (Annulus.outside_rank_of hr h ht hp)⟩

theorem estimates (hr : 0 < r) (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T)
    {U : ℕ → H →L[ℂ] H} (hU : Tendsto U atTop (𝓝 T)) :
    ∃ a b C : ℝ, 0 < a ∧ a < r ∧ r < b ∧ 0 < C ∧
      ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k →
        (∀ x : H, Contours.outer r (U n) x = 0 → ‖(U n ^ k) x‖ ≤ C * a ^ k * ‖x‖) ∧
        (∀ x : H, x ∈ Annulus.ran (Contours.outer r (U n)) →
          b ^ k / C * ‖x‖ ≤ ‖(U n ^ k) x‖) := by
  obtain ⟨a,b,C,ha,har,hrb,hC,h⟩ := Contours.estimates hr h
  exact ⟨a,b,C,ha,har,hrb,hC,hU.eventually h⟩

#print axioms limit_rank
#print axioms estimates
end HilbertPolya.Spectral.OperatorRieszLimit
