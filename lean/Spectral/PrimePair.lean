import Spectral.PrimeTransfer
import Spectral.OneLength
import Mathlib.Data.Nat.Prime.Infinite

/-! Precision synchronization, conditional on the arithmetic supply for each large prime.
The two primes are fixed before selecting J. The scale witnesses may differ. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Filter Refinement Arithmetic

def AtPrecision {q : ℕ} (J : ℕ) (hq : q.Prime) (large : 1000000 < q) : Prop :=
  ∃ H C : ℝ, 0 ≤ H ∧ 0 ≤ C ∧ ∃ᶠ l : ℕ in atTop, Regular (prescribed J hq large) l →
    Nonempty (OneExample (prescribed J hq large) hq l H C)

/-- The common-precision argument only uses the indicated portion of the B06 target. -/
def ArithmeticSupply : Prop :=
  ∀ (q : ℕ) (hq : q.Prime) (large : 1000000 < q),
    ∀ᶠ J : ℕ in atTop, AtPrecision J hq large

theorem AtPrecision.length {q J : ℕ} {hq : q.Prime} {large : 1000000 < q}
    (h : AtPrecision J hq large) (hJ : 100000 ≤ J) : LengthBound J hq large := by
  obtain ⟨_,_,ha,hb,hs⟩ := h
  exact one_length theta_log_limit hq large hJ ha hb hs

theorem ArithmeticSupply.pair (a : ArithmeticSupply) :
    ∃ (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lp : 1000000 < p) (lq : 1000000 < q),
      p ≠ q ∧ ∀ᶠ J : ℕ in atTop, 100000 ≤ J ∧ AtPrecision J hp lp ∧ AtPrecision J hq lq := by
  obtain ⟨p,lp,hp⟩ := Nat.exists_infinite_primes (1000000+1)
  obtain ⟨q,lq,hq⟩ := Nat.exists_infinite_primes (p+1)
  have hp' : 1000000 < p := lp
  have hpq : p < q := lq
  have hq' := hp'.trans hpq
  exact ⟨p,q,hp,hq,hp',hq',hpq.ne,
    (eventually_ge_atTop _).and ((a p hp hp').and (a q hq hq'))⟩

theorem ArithmeticSupply.lengths (a : ArithmeticSupply) :
    ∃ (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lp : 1000000 < p) (lq : 1000000 < q),
      p ≠ q ∧ ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
        LengthBound J hp lp ∧ LengthBound J hq lq := by
  obtain ⟨p,q,hp,hq,lp,lq,hn,h⟩ := a.pair
  refine ⟨p,q,hp,hq,lp,lq,hn,?_⟩
  intro N
  obtain ⟨J,hN,hJ,h₁,h₂⟩ := ((eventually_ge_atTop N).and h).exists
  exact ⟨J,hN,hJ,h₁.length hJ,h₂.length hJ⟩

/-- Only comparison fibers. The operator and the construction of a are separate. -/
theorem ArithmeticSupply.detect (a : ArithmeticSupply) :
    (∀ z ∈ XiZeros, z.im = 0) ∧
    (∀ z : ℂ, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z) ↔ z ∈ XiZeros) ∧
    (∀ z ∈ XiZeros, Nonempty (SignedFiber (@radialPair XiZeros XiOrder) z ≃ Fin (XiOrder z))) := by
  obtain ⟨_,_,hp,hq,lp,lq,hn,h⟩ := a.lengths
  exact detection_of_length hp hq lp lq hn h

#check ArithmeticSupply
#check AtPrecision
#check AtPrecision.length
#check ArithmeticSupply.pair
#check ArithmeticSupply.lengths
#check ArithmeticSupply.detect
#print axioms AtPrecision.length
#print axioms ArithmeticSupply.pair
#print axioms ArithmeticSupply.lengths
#print axioms ArithmeticSupply.detect
end HilbertPolya.Spectral.PrimeBands
