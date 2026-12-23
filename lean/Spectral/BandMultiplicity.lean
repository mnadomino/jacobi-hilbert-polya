import Spectral.TwoPrime

/-! Index opposite pairs by the positive-real-part member and an order
label. These are comparison indices only. No operator is defined here. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral
variable {Z : Set ℂ} {m : ℂ → ℕ} {p q : ℕ}

abbrev PairLabel (Z : Set ℂ) (m : ℂ → ℕ) :=
  Σ t : {s : ℂ // s ∈ Z ∧ 0 < s.re}, Fin (m t.val)

def repPair (x : PairLabel Z m) : ℂ := x.1.val

abbrev SignedFiber {ι : Type} (s : ι → ℂ) (z : ℂ) :=
  {x : ι × Bool // signedOccurrence s x = z}

def swapSign {ι : Type} (s : ι → ℂ) (z : ℂ) : SignedFiber s z ≃ SignedFiber s (-z) where
  toFun x := ⟨(x.val.1,!x.val.2),by
    refine Eq.trans ?_ (congrArg Neg.neg x.property)
    rcases x with ⟨⟨i,_|_⟩,_⟩ <;> simp [signedOccurrence]⟩
  invFun x := ⟨(x.val.1,!x.val.2),by
    refine Eq.trans ?_ ((congrArg Neg.neg x.property).trans (neg_neg z))
    rcases x with ⟨⟨i,_|_⟩,_⟩ <;> simp [signedOccurrence]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

def positiveFiber (m : ℂ → ℕ) (z : ℂ) (hz : z ∈ Z) (hp : 0 < z.re) :
    Fin (m z) ≃ SignedFiber (@repPair Z m) z := by
  let f : Fin (m z) → SignedFiber (@repPair Z m) z :=
    fun k => ⟨(⟨⟨z,hz,hp⟩,k⟩,false),rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    have hi := congrArg (fun x : SignedFiber (@repPair Z m) z => x.val.1.2.val) he
    exact Fin.ext hi
  · rintro ⟨⟨⟨⟨t,ht,hp'⟩,k⟩,b⟩,he⟩
    cases b
    · change t = z at he
      subst t
      exact ⟨k,rfl⟩
    · change -t = z at he
      rw [← he,Complex.neg_re] at hp
      linarith

def SpectrumData.signedLabels (h : SpectrumData Z m) (z : ℂ) (hz : z ∈ Z) :
    SignedFiber (@repPair Z m) z ≃ Fin (m z) := by
  by_cases hp : 0 < z.re
  · exact (positiveFiber m z hz hp).symm
  · have hn : 0 < (-z).re := by
      rw [Complex.neg_re]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) (h.offAxis _ hz))
    exact (swapSign _ z).trans (((positiveFiber m (-z) (h.neg _ hz).1 hn).symm).trans
      (finCongr (h.neg _ hz).2))

def radialPair (x : PairLabel Z m) : ℂ := (‖repPair x‖ : ℂ)

def TwoBands.multiplicity (b : TwoBands Z m p q) (h : SpectrumData Z m)
    (z : ℂ) (hz : z ∈ Z) : SignedFiber (@radialPair Z m) z ≃ Fin (m z) :=
  (occurrenceFiberEquiv (b.occurrences h (s := @repPair Z m) (fun x => x.1.property.1)) z).trans
    (h.signedLabels z hz)

theorem TwoBands.support (b : TwoBands Z m p q) (h : SpectrumData Z m) (z : ℂ) :
    Nonempty (SignedFiber (@radialPair Z m) z) ↔ z ∈ Z := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨⟨i,a⟩,he⟩ := occurrenceFiberEquiv
      (b.occurrences h (s := @repPair Z m) (fun i => i.1.property.1)) z x
    rw [← he]
    cases a
    · exact i.1.property.1
    · exact (h.neg i.1.val i.1.property.1).1
  · intro hz
    exact ⟨(b.multiplicity h z hz).symm ⟨0,h.orders z hz⟩⟩

#print axioms swapSign
#print axioms positiveFiber
#print axioms SpectrumData.signedLabels
#print axioms TwoBands.multiplicity
#print axioms TwoBands.support
end HilbertPolya.Spectral
