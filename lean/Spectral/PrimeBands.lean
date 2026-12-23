import Spectral.BandMultiplicity

/-! Detection §6.1. Tie the two functions to the selected inner cells
and the Gaussian smoothing of the actual weighted primes. The choices
of translates, the three estimates and the analytic spectrum data
must still be supplied for the arithmetic application. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical Real

def cellCount (q J l : ℕ) := q * ((q ^ l)^J)^3
def upper (q J l : ℕ) := ((q ^ l)^J)^2 * (q ^ l)^102
def weight (p : ℕ) : ℝ := ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) * Real.log p

/-- Zero-based cell indices. The zero scale is unused. -/
structure Selection (q J : ℕ) where
  shift : ∀ l : ℕ, Fin (cellCount q J l) → ℤ
  bounds : ∀ l : ℕ, 0 < l → ∀ i, -(l : ℤ) ≤ shift l i ∧ shift l i < l

variable {q J p : ℕ} {Z : Set ℂ} {m : ℂ → ℕ}
def cell (b : Selection q J) (l : ℕ) (i : Fin (cellCount q J l)) : Set ℝ :=
  let a := Real.log q / cellCount q J l
  let offset := (b.shift l i : ℝ) * Real.log q
  let ε := (bandM q J l ^ 7)⁻¹
  Icc (i.val * a + offset + ε) (((i.val : ℝ)+1) * a + offset - ε)

def selected (b : Selection q J) (l : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (upper q J l + 1),
    if p.Prime ∧ ∃ i, Real.log p - bandTime q J l + u ∈ cell b l i
    then weight p else 0

def kernel (q J : ℕ) (T x : ℝ) : ℝ :=
  let v := bandVariance J * T
  ∫ y in (0 : ℝ)..Real.log q,
    Real.exp (-((x-y)^2) / (2*v)) / Real.sqrt (2 * π * v)

def term (q J : ℕ) (T u : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then weight p * kernel q J T (Real.log p - T + u) else 0

def smooth (q J : ℕ) (T u : ℝ) := ∑' p : ℕ, term q J T u p

structure Estimates (Z : Set ℂ) (m : ℂ → ℕ) (b : Selection q J) : Prop where
  exceptional : ∃ H : ℝ, 0 ≤ H ∧ ∃ᶠ l : ℕ in atTop, volume.real
    {u ∈ bandDomain q J l | Real.log q + 6 * Real.log (bandM q J l) / bandM q J l ≤
      selected b l u} ≤ H + 1 / 8
  approx : ∀ᶠ l : ℕ in atTop,
    IntegrableOn (fun u => |selected b l u - smooth q J (bandTime q J l) u|) (bandDomain q J l) ∧
    (∫ u in bandDomain q J l, |selected b l u - smooth q J (bandTime q J l) u|) ≤
      1 / bandM q J l
  expansion : ∀ d D : ℝ, d ≤ D → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc d D,
    Summable (term q J T (-δ)) ∧
    |smooth q J T (-δ) - (Real.log q -
      (∑' t : Z, gaussianTerm m (bandVariance J) (Real.log q) T δ t).re)| ≤
      C * (1 + T)^2 * Real.exp ((-1 / 2 + bandVariance J / 8) * T)

theorem Estimates.band {b : Selection q J} (h : Estimates Z m b) :
    Nonempty (BandInput Z m q J) := by
  obtain ⟨H,hH,he⟩ := h.exceptional
  refine ⟨⟨selected b,smooth q J,H,hH,he,h.approx,?_⟩⟩
  intro d D hd
  obtain ⟨C,hC,hc⟩ := h.expansion d D hd
  exact ⟨C,hC,hc.mono fun _ ht δ hδ => (ht δ hδ).2⟩

theorem detection (data : SpectrumData Z m) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (a : ∀ J, Selection p J) (b : ∀ J, Selection q J)
    (common : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ Estimates Z m (a J) ∧ Estimates Z m (b J)) :
    (∀ z ∈ Z, z.im = 0) ∧
    (∀ z : ℂ, Nonempty (SignedFiber (@radialPair Z m) z) ↔ z ∈ Z) ∧
    (∀ z ∈ Z, Nonempty (SignedFiber (@radialPair Z m) z ≃ Fin (m z))) := by
  have both : TwoBands Z m p q := by
    refine ⟨hp,hq,hne,fun N => ?_⟩
    obtain ⟨J,hJ,h₁,h₂⟩ := common N
    exact ⟨J,hJ,h₁.band,h₂.band⟩
  exact ⟨both.real data,both.support data,fun z hz => ⟨both.multiplicity data z hz⟩⟩

#print axioms Estimates.band
#print axioms detection
end HilbertPolya.Spectral.PrimeBands
