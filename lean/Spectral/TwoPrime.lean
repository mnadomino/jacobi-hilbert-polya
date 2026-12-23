import Spectral.BandRate

/-! Conditional two-prime detection. The primes are fixed across a
common unbounded family of precisions. Their scale witnesses may differ. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral
open scoped ComplexConjugate

structure SpectrumData (Z : Set ℂ) (m : ℂ → ℕ) : Prop where
  strip : ∀ t ∈ Z, |t.im| ≤ 1 / 2
  bounded : ∀ R : ℝ, {s ∈ Z | |s.re| ≤ R}.Finite
  offAxis : ∀ s ∈ Z, s.re ≠ 0
  orders : ∀ s ∈ Z, 0 < m s
  neg : ∀ s ∈ Z, -s ∈ Z ∧ m (-s) = m s
  conjugate : ∀ s ∈ Z, conj s ∈ Z ∧ m (conj s) = m s
  count : RadialOrderBound Z m

structure TwoBands (Z : Set ℂ) (m : ℂ → ℕ) (p q : ℕ) : Prop where
  first : p.Prime
  second : q.Prime
  distinct : p ≠ q
  common : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧
    Nonempty (BandInput Z m p J) ∧ Nonempty (BandInput Z m q J)

variable {Z : Set ℂ} {m : ℂ → ℕ} {p q J : ℕ}

theorem SpectrumData.single (h : SpectrumData Z m)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (bp : BandInput Z m p J) (bq : BandInput Z m q J) :
    ∀ z ∈ Z, singleVarianceTest (deficitKappa J) z := by
  intro z hz
  obtain ⟨s,⟨_,lead,_,hm,hsym,choose⟩,_⟩ :=
    shifted_leadingPair_twoPeriods (bandVariance_pos J) ⟨z,hz⟩ h.strip h.bounded
      h.offAxis m h.orders h.neg h.conjugate
  obtain ⟨r,hr,hprime,hM⟩ := choose p q hp hq hne
  have bound : gaussianRate (bandVariance J) (detectionAlpha s) ≤
      -1/2 + 50 * deficitKappa J := by
    rcases hr with rfl|rfl
    · exact bp.rate hprime h.strip h.count lead hm hsym hM
    · exact bq.rate hprime h.strip h.count lead hm hsym hM
  have both (t : ℂ) (ht : t ∈ Z) :=
    (lead.maximal (detectionAlpha t) ⟨t,ht,rfl⟩).trans bound
  unfold singleVarianceTest
  rcases le_total z.im 0 with hh|hh
  · have he := both z hz
    rw [gaussianRate,detectionAlpha_re,detectionAlpha_im,bandVariance] at he
    rw [abs_of_nonpos hh]
    linarith only [he]
  · have he := both (-z) (h.neg z hz).1
    rw [gaussianRate,detectionAlpha_re,detectionAlpha_im,bandVariance,
      Complex.neg_re,Complex.neg_im,neg_neg,neg_sq] at he
    rw [abs_of_nonneg hh]
    linarith only [he]

theorem TwoBands.precisions (b : TwoBands Z m p q) (h : SpectrumData Z m) (N : ℕ) :
    ∃ J : ℕ, N ≤ J ∧ ∀ z ∈ Z, singleVarianceTest (deficitKappa J) z := by
  obtain ⟨J,hJ,⟨bp⟩,⟨bq⟩⟩ := b.common N
  exact ⟨J,hJ,h.single b.first b.second b.distinct bp bq⟩

theorem TwoBands.real (b : TwoBands Z m p q) (h : SpectrumData Z m) (z : ℂ) (hz : z ∈ Z) :
    z.im = 0 := by
  apply im_eq_zero_of_singleVariance
  intro N
  obtain ⟨J,hJ,ht⟩ := b.precisions h N
  exact ⟨J,hJ,ht z hz⟩

theorem TwoBands.occurrences {ι : Type*} {s : ι → ℂ}
    (b : TwoBands Z m p q) (h : SpectrumData Z m) (hs : ∀ i, s i ∈ Z) :
    OccurrenceTests s := by
  apply occurrenceTests_of_singleVariance
  intro i N
  obtain ⟨J,hJ,ht⟩ := b.precisions h N
  exact ⟨J,hJ,ht (s i) (hs i)⟩

#print axioms SpectrumData.single
#print axioms TwoBands.precisions
#print axioms TwoBands.real
#print axioms TwoBands.occurrences
end HilbertPolya.Spectral
