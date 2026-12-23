import Spectral.Prescribed
import Spectral.AllTimes

/-! The two remaining prime estimates for the prescribed selection.
The abstract comparison fibers have yet to be realized by the operator. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set Refinement
variable {Z : Set ℂ} {m : ℂ → ℕ} {p q J : ℕ}

def LengthBound (J : ℕ) (hq : q.Prime) (large : 1000000 < q) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∃ᶠ l : ℕ in atTop, volume.real
    {u ∈ bandDomain q J l | Real.log q + 6 * Real.log (bandM q J l) / bandM q J l ≤
      selected (prescribed J hq large) l u} ≤ H + 1 / 8

def ExpansionBound (Z : Set ℂ) (m : ℂ → ℕ) (q J : ℕ) : Prop :=
  ∀ d D : ℝ, d ≤ D → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc d D,
    |smooth q J T (-δ) - (Real.log q -
      (∑' t : Z, gaussianTerm m (bandVariance J) (Real.log q) T δ t).re)| ≤
      C * (1 + T)^2 * Real.exp ((-1 / 2 + bandVariance J / 8) * T)

theorem prescribed_estimates (hq : q.Prime) (large : 1000000 < q) (hJ : 100000 ≤ J)
    (len : LengthBound J hq large) (expansion : ExpansionBound Z m q J) :
    Estimates Z m (prescribed J hq large) :=
  ⟨len,prescribed_approx hq large hJ,Normal.expansion_of_bound hq expansion⟩

theorem prescribed_detection (data : SpectrumData Z m)
    (hp : p.Prime) (hq : q.Prime) (hp' : 1000000 < p) (hq' : 1000000 < q) (hne : p ≠ q)
    (common : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ LengthBound J hp hp' ∧ LengthBound J hq hq' ∧
      ExpansionBound Z m p J ∧ ExpansionBound Z m q J) :
    (∀ z ∈ Z, z.im = 0) ∧
    (∀ z : ℂ, Nonempty (SignedFiber (@radialPair Z m) z) ↔ z ∈ Z) ∧
    (∀ z ∈ Z, Nonempty (SignedFiber (@radialPair Z m) z ≃ Fin (m z))) := by
  apply detection data hp hq hne (fun j => prescribed j hp hp') (fun j => prescribed j hq hq')
  intro N
  obtain ⟨J,hJ,lp,lq,ep,eq⟩ := common (max N 100000)
  obtain ⟨hn,hmin⟩ := max_le_iff.mp hJ
  exact ⟨J,hn,prescribed_estimates hp hp' hmin lp ep,prescribed_estimates hq hq' hmin lq eq⟩

#check prescribed_detection
#print axioms prescribed_estimates
#print axioms prescribed_detection
end HilbertPolya.Spectral.PrimeBands
