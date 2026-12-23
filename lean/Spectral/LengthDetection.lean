import Spectral.SpectralLine

/-! Detection for the actual completed function. Only the exceptional
length estimate for the prescribed selection is an input. These are
comparison fibers. An arithmetic operator realization is separate. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Arithmetic

variable {p q : ℕ}

theorem actual_estimates (hq : q.Prime) (hq' : 1000000 < q) {J : ℕ} (hJ : 100000 ≤ J)
    (len : LengthBound J hq hq') :
    Estimates XiZeros XiOrder (Refinement.prescribed J hq hq') :=
  prescribed_estimates hq hq' hJ len (expansion hq J)

theorem detection_of_length
    (hp : p.Prime) (hq : q.Prime) (hp' : 1000000 < p) (hq' : 1000000 < q) (hne : p ≠ q)
    (lengths : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
      LengthBound J hp hp' ∧ LengthBound J hq hq') :
    (∀ z ∈ XiZeros, z.im = 0) ∧
    (∀ z : ℂ, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z) ↔ z ∈ XiZeros) ∧
    (∀ z ∈ XiZeros, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z ≃ Fin (XiOrder z))) := by
  apply detection Xi_data hp hq hne (fun j => Refinement.prescribed j hp hp')
    (fun j => Refinement.prescribed j hq hq')
  intro N
  obtain ⟨J,hJ,hlo,ep,eq⟩ := lengths N
  exact ⟨J,hJ,actual_estimates hp hp' hlo ep,actual_estimates hq hq' hlo eq⟩

theorem zeta_of_length
    (hp : p.Prime) (hq : q.Prime) (hp' : 1000000 < p) (hq' : 1000000 < q) (hne : p ≠ q)
    (lengths : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
      LengthBound J hp hp' ∧ LengthBound J hq hq') :
    RiemannHypothesis ∧
    (∀ w : ℂ, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) (parameter w)) ↔
      NontrivialZero w) ∧
    (∀ w : ℂ, NontrivialZero w → Nonempty
      (SignedFiber (@radialPair XiZeros XiOrder) (parameter w) ≃
        Fin (analyticOrderNatAt riemannZeta w))) := by
  obtain ⟨hr,hs,hm⟩ := detection_of_length hp hq hp' hq' hne lengths
  refine ⟨reality_iff.mp hr,fun w => ?_,fun w hw => ?_⟩
  · rw [hs,Xi_iff,coord_parameter]
  · have hz : parameter w ∈ XiZeros := (Xi_iff _).mpr (by rwa [coord_parameter])
    simpa only [parameter_order hz,coord_parameter] using hm _ hz

#check LengthBound
#check detection_of_length
#check zeta_of_length
#print axioms actual_estimates
#print axioms detection_of_length
#print axioms zeta_of_length
end HilbertPolya.Spectral.PrimeBands
