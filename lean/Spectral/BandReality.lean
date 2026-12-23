import Spectral.BandMultiplicity

/-! Arithmetic routes that supply reality of the parameters can use the same
signed occurrence labels and analytic orders as the two-band route. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral

theorem occurrenceTests_of_real {ι : Type*} {s : ι → ℂ} (real : ∀ i, (s i).im = 0) :
    OccurrenceTests s := by
  intro i N
  refine ⟨N, le_rfl, ?_⟩
  intro v hv hsmall
  have hk0 := kappa_pos N
  have hk1 : deficitKappa N ≤ 1 := by
    unfold deficitKappa
    apply (div_le_iff₀ (by positivity)).2
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hsquare : deficitKappa N ^ 2 ≤ deficitKappa N := by
    nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hk1)]
  have hv' : v ≤ deficitKappa N / 200 := hsmall.trans
    (div_le_div_of_nonneg_right hsquare (by norm_num))
  rw [real i, abs_zero, zero_add]
  nlinarith [mul_nonneg hv.le (sq_nonneg (s i).re)]

namespace SpectrumData

variable {Z : Set ℂ} {m : ℂ → ℕ}

def multiplicity_of_real (h : SpectrumData Z m) (real : ∀ s ∈ Z, s.im = 0)
    (z : ℂ) (hz : z ∈ Z) : SignedFiber (@radialPair Z m) z ≃ Fin (m z) :=
  (occurrenceFiberEquiv
    (occurrenceTests_of_real (s := @repPair Z m) (fun i => real _ i.1.property.1)) z).trans
    (h.signedLabels z hz)

theorem support_of_real (h : SpectrumData Z m) (real : ∀ s ∈ Z, s.im = 0) (z : ℂ) :
    Nonempty (SignedFiber (@radialPair Z m) z) ↔ z ∈ Z := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨⟨i, sign⟩, rfl⟩ := occurrenceFiberEquiv
      (occurrenceTests_of_real (s := @repPair Z m) (fun i => real _ i.1.property.1)) z x
    cases sign
    · exact i.1.property.1
    · exact (h.neg _ i.1.property.1).1
  · intro hz
    exact ⟨(h.multiplicity_of_real real z hz).symm ⟨0, h.orders z hz⟩⟩

end SpectrumData

#print axioms occurrenceTests_of_real
#print axioms SpectrumData.multiplicity_of_real
#print axioms SpectrumData.support_of_real

end HilbertPolya.Spectral
