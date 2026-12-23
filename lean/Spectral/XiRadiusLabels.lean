import Spectral.BandMultiplicity
import Spectral.XiSpectrum

/-! Canonical comparison labels at a fixed signed radius. -/
set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace HilbertPolya.Spectral.Arithmetic.RadiusLabels

/-- Positive-real-part representatives at a fixed radius. -/
def reps (r : ℝ) : Finset ℂ := by
  classical
  exact ((Xi_data.bounded r).toFinset).filter (fun s => 0 < s.re ∧ ‖s‖ = r)

@[simp] theorem mem_reps {r : ℝ} {s : ℂ} :
    s ∈ reps r ↔ s ∈ XiZeros ∧ 0 < s.re ∧ ‖s‖ = r := by
  classical
  unfold reps
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  constructor
  · exact fun h => ⟨h.1.1, h.2.1, h.2.2⟩
  · rintro ⟨hz, hp, hr⟩
    exact ⟨⟨hz, (Complex.abs_re_le_norm s).trans_eq hr⟩, hp, hr⟩

theorem transversal (r : ℝ) :
    (∀ s ∈ reps r, s ∈ XiZeros ∧ ‖s‖ = r) ∧
    (∀ s ∈ XiZeros, ‖s‖ = r → ∃ t ∈ reps r, t = s ∨ t = -s) ∧
    (∀ s ∈ reps r, ∀ t ∈ reps r, t = s ∨ t = -s → t = s) := by
  refine ⟨fun s hs => ⟨(mem_reps.mp hs).1, (mem_reps.mp hs).2.2⟩, ?_, ?_⟩
  · intro s hs hr
    rcases lt_or_gt_of_ne (Xi_off s hs) with hn | hp
    · exact ⟨-s, mem_reps.mpr ⟨(XiZeros_neg s hs).1,
        by rw [Complex.neg_re]; exact neg_pos.mpr hn, by simpa using hr⟩, Or.inr rfl⟩
    · exact ⟨s, mem_reps.mpr ⟨hs, hp, hr⟩, Or.inl rfl⟩
  · intro s hs t ht h
    rcases h with h | rfl
    · exact h
    · have hs' := (mem_reps.mp hs).2.1
      have ht' := (mem_reps.mp ht).2.1
      rw [Complex.neg_re] at ht'
      linarith

abbrev Label (r : ℝ) := Σ s : ↥(reps r), Fin (XiOrder (s : ℂ))

/-- The band convention uses `true` for the negative occurrence. -/
def signedRadius (r : ℝ) (neg : Bool) : ℂ := if neg then -(r : ℂ) else (r : ℂ)

private theorem norm_signedRadius (r : ℝ) (neg : Bool) :
    ‖signedRadius r neg‖ = |r| := by
  cases neg <;> simp [signedRadius]

private theorem signedRadius_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (signedRadius r) := by
  intro a b h
  have he := congrArg Complex.re h
  cases a <;> cases b <;> simp [signedRadius] at he ⊢ <;> linarith

def signedFiber {r : ℝ} (hr : 0 < r) (neg : Bool) :
    Label r ≃ SignedFiber (@radialPair XiZeros XiOrder) (signedRadius r neg) where
  toFun x :=
    let h := mem_reps.mp x.1.property
    ⟨(⟨⟨x.1.val, h.1, h.2.1⟩, x.2⟩, neg), by
      simp [signedOccurrence, radialPair, repPair, h.2.2, signedRadius]⟩
  invFun x :=
    let s := x.val.1.1
    have hn : ‖s.val‖ = r := by
      have he := congrArg norm x.property
      cases h : x.val.2 <;>
        simpa [h, signedOccurrence, radialPair, repPair, norm_signedRadius, abs_of_pos hr] using he
    ⟨⟨s.val, mem_reps.mpr ⟨s.property.1, s.property.2, hn⟩⟩, x.val.1.2⟩
  left_inv := by rintro ⟨⟨s, hs⟩, k⟩; rfl
  right_inv := by
    rintro ⟨⟨⟨⟨s, hs, hp⟩, k⟩, b⟩, he⟩
    have hn : ‖s‖ = r := by
      have hn' := congrArg norm he
      cases b <;>
        simpa [signedOccurrence, radialPair, repPair, norm_signedRadius, abs_of_pos hr] using hn'
    have hb : b = neg := signedRadius_injective hr (by
      simpa [signedOccurrence, radialPair, repPair, hn, signedRadius] using he)
    subst b
    rfl

theorem card_label (r : ℝ) :
    Fintype.card (Label r) = ∑ s ∈ reps r, XiOrder s := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.univ_eq_attach, Finset.sum_attach]

#print axioms mem_reps
#print axioms transversal
#print axioms signedFiber
#print axioms card_label

end HilbertPolya.Spectral.Arithmetic.RadiusLabels
