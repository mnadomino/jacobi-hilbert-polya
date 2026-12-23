import Spectral.BandTransfer
import Spectral.ScaleGain
import Spectral.DetectionGain

/-! Detection at a fixed prime and precision. The two functions are
inputs. The selected arithmetic family must supply the band estimate,
the integral approximation and the explicit formula for that same family. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral
open MeasureTheory Filter Set
open scoped ComplexConjugate

def bandVariance (J : ℕ) := deficitKappa J ^ 2 / 200
def bandDomain (q J l : ℕ) :=
  Icc (-(deficitKappa J * bandTime q J l)) (deficitKappa J * bandTime q J l)

structure BandInput (Z : Set ℂ) (m : ℂ → ℕ) (q J : ℕ) where
  f : ℕ → ℝ → ℝ
  smooth : ℝ → ℝ → ℝ
  H : ℝ
  nonneg : 0 ≤ H
  exceptional : ∃ᶠ l : ℕ in atTop, volume.real
    {u ∈ bandDomain q J l | Real.log q + 6 * Real.log (bandM q J l) / bandM q J l ≤ f l u}
      ≤ H + 1 / 8
  approx : ∀ᶠ l : ℕ in atTop,
    IntegrableOn (fun u => |f l u - smooth (bandTime q J l) u|) (bandDomain q J l) ∧
    (∫ u in bandDomain q J l, |f l u - smooth (bandTime q J l) u|) ≤ 1 / bandM q J l
  expansion : ∀ d D : ℝ, d ≤ D → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc d D,
    |smooth T (-δ) - (Real.log q -
      (∑' t : Z, gaussianTerm m (bandVariance J) (Real.log q) T δ t).re)| ≤
      C * (1 + T)^2 * Real.exp ((-1 / 2 + bandVariance J / 8) * T)

theorem kappa_pos (J : ℕ) : 0 < deficitKappa J := by
  unfold deficitKappa
  positivity

theorem bandVariance_pos (J : ℕ) : 0 < bandVariance J :=
  div_pos (pow_pos (kappa_pos J) _) (by norm_num)

theorem bandVariance_lt (J : ℕ) : bandVariance J / 8 < 50 * deficitKappa J := by
  have h := kappa_pos J
  have hb : deficitKappa J ≤ 1 := by
    unfold deficitKappa
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) J]
  unfold bandVariance
  nlinarith only [h,hb,mul_le_mul_of_nonneg_left hb h.le]

variable {Z : Set ℂ} {m : ℂ → ℕ} {q J : ℕ} {s : ℂ}

theorem BandInput.rate (b : BandInput Z m q J) (hq : q.Prime)
    (strip : ∀ t ∈ Z, |t.im| ≤ 1 / 2) (count : RadialOrderBound Z m)
    (lead : LeadingPair (detectionAlpha '' Z) (bandVariance J) (detectionAlpha s))
    (hm : 0 < m s) (hsym : m (-conj s) = m s)
    (hne : periodMultiplier (Real.log q) (detectionAlpha s) ≠ 0) :
    gaussianRate (bandVariance J) (detectionAlpha s) ≤ -1/2 + 50 * deficitKappa J := by
  by_contra! high
  let v := bandVariance J
  let P := Real.log q
  let ρ := gaussianRate v (detectionAlpha s)
  have hp : 0 ≤ P := (Real.log_pos (by exact_mod_cast hq.one_lt : (1 : ℝ) < q)).le
  obtain ⟨d,hd,hdx⟩ := lead.detectionGain (bandVariance_pos J) strip count hm hsym hp hne
  obtain ⟨D,hD,hlen⟩ := gaussianPhase_length lead.pos v P d (b.H + 1/8)
  obtain ⟨c,hc,hg⟩ := hdx D hD.le
  let err := fun T δ => b.smooth T (-δ) - (P - (∑' t : Z, gaussianTerm m v P T δ t).re)
  obtain ⟨C,hC,he⟩ := b.expansion d D hD.le
  have gap : -1/2 + v / 8 < ρ :=
    lt_trans (add_lt_add_right (bandVariance_lt J) _) high
  have gain := hg err (gaussianResidual_small gap hC he)
  have ht := bandTime_atTop (J := J) hq
  have large := (ht.const_mul_atTop (kappa_pos J)).eventually (eventually_ge_atTop D)
  obtain ⟨l,hsmall,⟨hi,ha⟩,hl,hscale,hgain⟩ := (b.exceptional.and_eventually
    (b.approx.and (large.and ((band_gain hq high hc).and (ht.eventually gain))))).exists
  let T := bandTime q J l
  have hm' : 0 < bandM q J l := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    unfold bandM
    positivity
  apply (not_lt_of_ge hsmall)
  apply band_transfer (g := b.smooth T) (hlen T) _ _ (one_div_pos.mpr hm') hi ha
  · intro δ hx
    have hδ : δ ∈ Icc d D := hx.1
    change D ≤ deficitKappa J * T at hl
    change -δ ∈ Icc (-(deficitKappa J * T)) (deficitKappa J * T)
    constructor <;> linarith only [hd,hδ.1,hδ.2,hl]
  · intro δ hx
    have h := hgain δ hx.1 hx.2
    unfold err at h
    dsimp only [P,T,v] at *
    linarith only [h,hscale]

#print axioms kappa_pos
#print axioms bandVariance_pos
#print axioms bandVariance_lt
#print axioms BandInput.rate
end HilbertPolya.Spectral
