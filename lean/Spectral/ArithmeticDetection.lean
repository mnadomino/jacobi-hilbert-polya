import Spectral.ArithmeticLine
import Spectral.ZetaParameters

/-! Two remaining inputs for identifying the comparison fibers. Both
are explicit hypotheses. The comparison has no operator attached yet. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Arithmetic

def LineInput (q J : ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ δ : ℝ, spectralLine (test q J T (T+δ))

variable {p q : ℕ}

theorem arithmetic_detection
    (hp : p.Prime) (hq : q.Prime) (hp' : 1000000 < p) (hq' : 1000000 < q) (hne : p ≠ q)
    (common : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ LengthBound J hp hp' ∧ LengthBound J hq hq' ∧
      LineInput p J ∧ LineInput q J) :
    (∀ z ∈ XiZeros, z.im = 0) ∧
    (∀ z : ℂ, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z) ↔ z ∈ XiZeros) ∧
    (∀ z ∈ XiZeros, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z ≃ Fin (XiOrder z))) := by
  apply detection_of_identity Xi_data gamma_integrable hp hq hp' hq' hne
  intro N
  obtain ⟨J,hJ,a,b,c,d⟩ := common N
  exact ⟨J,hJ,a,b,identity_of_line hp J c,identity_of_line hq J d⟩

/-- Use the actual nontrivial zeta zeros with their analytic orders.
This consequence has the same two inputs as arithmetic_detection. -/
theorem zeta_detection
    (hp : p.Prime) (hq : q.Prime) (hp' : 1000000 < p) (hq' : 1000000 < q) (hne : p ≠ q)
    (common : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ LengthBound J hp hp' ∧ LengthBound J hq hq' ∧
      LineInput p J ∧ LineInput q J) :
    RiemannHypothesis ∧
    (∀ w : ℂ, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) (parameter w)) ↔
      NontrivialZero w) ∧
    (∀ w : ℂ, NontrivialZero w → Nonempty
      (SignedFiber (@radialPair XiZeros XiOrder) (parameter w) ≃
        Fin (analyticOrderNatAt riemannZeta w))) := by
  obtain ⟨hr,hs,hm⟩ := arithmetic_detection hp hq hp' hq' hne common
  refine ⟨reality_iff.mp hr,fun w => ?_,fun w hw => ?_⟩
  · rw [hs,Xi_iff,coord_parameter]
  · have hz : parameter w ∈ XiZeros := (Xi_iff _).mpr (by rwa [coord_parameter])
    simpa only [parameter_order hz,coord_parameter] using hm _ hz

#check arithmetic_detection
#check zeta_detection
#print axioms arithmetic_detection
#print axioms zeta_detection
end HilbertPolya.Spectral.PrimeBands
