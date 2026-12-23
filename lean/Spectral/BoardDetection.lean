import Spectral.ThetaLimit
import Spectral.ThetaCorrection
import Spectral.BoardLength
import Spectral.LengthDetection

/-! Conditional composition. The ordinary prime theorem still needs an
elementary derivation, and the local inputs still need their arithmetic
construction. No spectral operator is defined here. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Arithmetic Real

variable {p q J : ℕ}

theorem length_of_board (theta : Tendsto (fun u => exp (-u)*thetaLog u) atTop (nhds 1))
    (hq : q.Prime) (large : 1000000 < q) (hJ : 100000 ≤ J)
    (localData : LocalInputs J hq large) : LengthBound J hq large :=
  length_of_local (ThetaWindow.intervals (corrected_theta theta)).unions hq large hJ localData

theorem detection_of_boards
    (theta : Tendsto (fun u => exp (-u)*thetaLog u) atTop (nhds 1))
    (hp : p.Prime) (hq : q.Prime) (hp' : 1000000 < p) (hq' : 1000000 < q) (hne : p ≠ q)
    (common : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
      LocalInputs J hp hp' ∧ LocalInputs J hq hq') :
    (∀ z ∈ XiZeros, z.im = 0) ∧
    (∀ z : ℂ, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z) ↔ z ∈ XiZeros) ∧
    (∀ z ∈ XiZeros, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z ≃ Fin (XiOrder z))) := by
  apply detection_of_length hp hq hp' hq' hne
  intro N
  obtain ⟨J,hJ,hlo,a,b⟩ := common N
  exact ⟨J,hJ,hlo,length_of_board theta hp hp' hlo a,length_of_board theta hq hq' hlo b⟩

theorem zeta_of_boards
    (theta : Tendsto (fun u => exp (-u)*thetaLog u) atTop (nhds 1))
    (hp : p.Prime) (hq : q.Prime) (hp' : 1000000 < p) (hq' : 1000000 < q) (hne : p ≠ q)
    (common : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
      LocalInputs J hp hp' ∧ LocalInputs J hq hq') :
    RiemannHypothesis ∧
    (∀ w : ℂ, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) (parameter w)) ↔
      NontrivialZero w) ∧
    (∀ w : ℂ, NontrivialZero w → Nonempty
      (SignedFiber (@radialPair XiZeros XiOrder) (parameter w) ≃
        Fin (analyticOrderNatAt riemannZeta w))) := by
  apply zeta_of_length hp hq hp' hq' hne
  intro N
  obtain ⟨J,hJ,hlo,a,b⟩ := common N
  exact ⟨J,hJ,hlo,length_of_board theta hp hp' hlo a,length_of_board theta hq hq' hlo b⟩

#check length_of_board
#check detection_of_boards
#check zeta_of_boards
#print axioms length_of_board
#print axioms detection_of_boards
#print axioms zeta_of_boards
end HilbertPolya.Spectral.PrimeBands
