import Spectral.PairWave
import Spectral.TiedMaxima
import Spectral.GaussianRemainder

/-!
Detection §6.4, paper/detection.tex lines 310–345. Sum over the original
distinct parameters, with orders inside gaussianTerm. The explicit formula
and its residual estimate remain inputs. Phase length is separate.
-/

noncomputable section
namespace HilbertPolya.Spectral

open Filter
open scoped ComplexConjugate

variable {Z : Set ℂ} {s : ℂ} {v P T : ℝ} {m : ℂ → ℕ}

/-- The two singletons, other ties and strict lower set partition Z.
Only the lower set requires a summability check. -/
theorem LeadingPair.hasSum_partition
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (f : ℂ → ℂ)
    (hbelow : Summable fun t : belowRate Z v (gaussianRate v (detectionAlpha s)) => f t) :
    HasSum (fun t : Z => f t)
      (f s + f (-conj s) + (∑' t : tiedMaxima Z v s, f t) +
        ∑' t : belowRate Z v (gaussianRate v (detectionAlpha s)), f t) := by
  let B := belowRate Z v (gaussianRate v (detectionAlpha s))
  let A := ({s} : Set ℂ) ∪ {-conj s}
  have hs : s ∈ Z := by
    obtain ⟨t, ht, he⟩ := lead.mem
    exact detectionAlpha_injective he ▸ ht
  have hc : -conj s ∈ Z := by
    obtain ⟨t, ht, he⟩ := lead.conj_mem
    exact detectionAlpha_injective (he.trans (detectionAlpha_neg_conj s).symm) ▸ ht
  have hne : s ≠ -conj s := by
    intro h
    have he := congrArg Complex.im ((congrArg detectionAlpha h).trans (detectionAlpha_neg_conj s))
    rw [Complex.conj_im] at he
    linarith only [lead.pos, he]
  have hpair : HasSum (fun t : A => f t) (f s + f (-conj s)) :=
    HasSum.add_disjoint (f := f) (Set.disjoint_singleton.mpr hne)
      (hasSum_singleton s f) (hasSum_singleton (-conj s) f)
  have hd : Disjoint A (tiedMaxima Z v s) := by
    apply Set.disjoint_left.mpr
    intro t ht hu
    change t = s ∨ t = -conj s at ht
    exact ht.elim hu.2.2.1 hu.2.2.2
  have hmax : A ∪ tiedMaxima Z v s =
      {t ∈ Z | gaussianRate v (detectionAlpha t) = gaussianRate v (detectionAlpha s)} := by
    ext t
    constructor
    · rintro (ha | ht)
      · change t = s ∨ t = -conj s at ha
        rcases ha with rfl | rfl
        · exact ⟨hs, rfl⟩
        · exact ⟨hc, by rw [detectionAlpha_neg_conj, gaussianRate_conj]⟩
      · exact ⟨ht.1, ht.2.1⟩
    · rintro ⟨ht, he⟩
      by_cases ha : t ∈ A
      · exact Or.inl ha
      exact Or.inr ⟨ht, he, fun h => ha (Or.inl h), fun h => ha (Or.inr h)⟩
  have hd' : Disjoint (A ∪ tiedMaxima Z v s) B := by
    rw [hmax]
    exact Set.disjoint_left.mpr fun _ ht hb => hb.2.ne ht.2
  have hall : (A ∪ tiedMaxima Z v s) ∪ B = Z := by
    rw [hmax]
    ext t
    exact ⟨fun h => h.elim And.left And.left, fun ht =>
      (lead.maximal _ ⟨t, ht, rfl⟩).eq_or_lt.imp (And.intro ht) (And.intro ht)⟩
  have ht : Summable fun t : tiedMaxima Z v s => f t := lead.tiedMaxima_finite.summable f
  have h := HasSum.add_disjoint (f := f) hd'
    (HasSum.add_disjoint (f := f) hd hpair ht.hasSum) hbelow.hasSum
  rw [hall] at h
  exact h

/-- Absolute convergence below the maximum follows from the count and strip.
The resulting HasSum also certifies convergence over all of Z. -/
theorem LeadingPair.gaussianTerm_hasSum
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (hv : 0 < v) (strip : ∀ t ∈ Z, |t.im| ≤ 1 / 2) (count : RadialOrderBound Z m)
    (hP : 0 ≤ P) (hT : 1 ≤ T) (δ : ℝ) :
    HasSum (fun t : Z => gaussianTerm m v P T δ t)
      (gaussianTerm m v P T δ s + gaussianTerm m v P T δ (-conj s) +
        (∑' t : tiedMaxima Z v s, gaussianTerm m v P T δ t) +
        ∑' t : belowRate Z v (gaussianRate v (detectionAlpha s)), gaussianTerm m v P T δ t) := by
  obtain ⟨_, _, h⟩ := lead.gaussianRemainder strip (count.summable_gaussianWeight hv strip)
  obtain ⟨_, _, hb⟩ := h P hP |δ|
  exact lead.hasSum_partition _ (hb T hT δ le_rfl).1.of_norm

/-- Fix the lower endpoint before choosing the length of the interval.
The pair supplies one amplitude, ties cost at most a quarter and the
lower rates cost strictly less than a quarter of the uniform lower bound. -/
theorem LeadingPair.subtractedSum_gain
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (hv : 0 < v) (strip : ∀ t ∈ Z, |t.im| ≤ 1 / 2) (count : RadialOrderBound Z m)
    (hm : 0 < m s) (hsym : m (-conj s) = m s)
    (hP : 0 ≤ P) (hne : periodMultiplier P (detectionAlpha s) ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ D : ℝ, d ≤ D → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Set.Icc d D,
        Real.cos (gaussianPhase v P T δ s) ≤ -(1 / 2) →
        c * Real.exp (gaussianRate v (detectionAlpha s) * T) <
          -(∑' t : Z, gaussianTerm m v P T δ t).re := by
  obtain ⟨d, hd, htie⟩ := lead.tiedMaxima_small hm hne
  refine ⟨d, hd, fun D _ => ?_⟩
  obtain ⟨a, ha, hamp⟩ := gaussianTerm_amplitude_uniform hm hne v d D
  refine ⟨a / 2, half_pos ha, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    lead.gaussianRemainder_small hv strip count hP D (show 0 < a / 4 by positivity)]
      with T hT hsmall
  intro δ hδ hcos
  have ht := (Complex.re_le_norm _).trans
    ((lead.norm_tiedMaxima_le m P T δ).trans (htie δ hδ.1 T))
  have hb := (Complex.re_le_norm _).trans_lt
    (hsmall δ (by rw [abs_of_pos (hd.trans_le hδ.1)]; exact hδ.2))
  rw [(lead.gaussianTerm_hasSum hv strip count hP hT δ).tsum_eq, Complex.add_re,
    Complex.add_re]
  linarith only [ht, hb, hamp T δ hδ, gaussianPair_gain hsym hcos]

/-- Uniform little-o in the residual is sufficient. The coefficient and
interval are chosen before the residual, whose size affects the time threshold. -/
theorem LeadingPair.detectionGain
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (hv : 0 < v) (strip : ∀ t ∈ Z, |t.im| ≤ 1 / 2) (count : RadialOrderBound Z m)
    (hm : 0 < m s) (hsym : m (-conj s) = m s)
    (hP : 0 ≤ P) (hne : periodMultiplier P (detectionAlpha s) ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ D : ℝ, d ≤ D → ∃ c : ℝ, 0 < c ∧
      ∀ E : ℝ → ℝ → ℝ,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Set.Icc d D,
          |E T δ| ≤ ε * Real.exp (gaussianRate v (detectionAlpha s) * T)) →
        ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Set.Icc d D,
          Real.cos (gaussianPhase v P T δ s) ≤ -(1 / 2) →
          P + c * Real.exp (gaussianRate v (detectionAlpha s) * T) <
            P - (∑' t : Z, gaussianTerm m v P T δ t).re + E T δ := by
  obtain ⟨d, hd, h⟩ := lead.subtractedSum_gain hv strip count hm hsym hP hne
  refine ⟨d, hd, fun D hD => ?_⟩
  obtain ⟨a, ha, hgain⟩ := h D hD
  refine ⟨a / 2, half_pos ha, fun E hE => ?_⟩
  filter_upwards [hgain, hE _ (half_pos ha)] with T hg he
  intro δ hδ hcos
  linarith only [hg δ hδ hcos, (abs_le.mp (he δ hδ)).1]

/-- The Gaussian explicit formula error meets the residual hypothesis of
detectionGain when its exponential rate is below the selected rate. -/
theorem gaussianResidual_small {d D ρ C : ℝ} {E : ℝ → ℝ → ℝ}
    (hgap : -1 / 2 + v / 8 < ρ) (hC : 0 ≤ C)
    (hE : ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Set.Icc d D,
      |E T δ| ≤ C * (1 + T) ^ 2 * Real.exp ((-1 / 2 + v / 8) * T)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Set.Icc d D,
      |E T δ| ≤ ε * Real.exp (ρ * T) := by
  let b := ρ - (-1 / 2 + v / 8)
  have hb : 0 < b := sub_pos.mpr hgap
  have hlim : Tendsto (fun T : ℝ => (4 * C) * (T ^ 2 * Real.exp (-b * T)))
      atTop (nhds 0) := by
    simpa only [Real.rpow_natCast, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2 : ℕ)) b hb).const_mul (4 * C)
  intro ε hε
  filter_upwards [hE, eventually_ge_atTop (1 : ℝ), hlim.eventually (gt_mem_nhds hε)]
    with T he hT hsmall
  intro δ hδ
  have hs : (1 + T) ^ 2 ≤ 4 * T ^ 2 := by
    nlinarith only [hT, sq_nonneg (T - 1)]
  calc
    _ ≤ _ := he δ hδ
    _ ≤ C * (4 * T ^ 2) * Real.exp ((-1 / 2 + v / 8) * T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) (Real.exp_pos _).le
    _ = (4 * C) * (T ^ 2 * Real.exp (-b * T)) * Real.exp (ρ * T) := by
      rw [show (-1 / 2 + v / 8) * T = -b * T + ρ * T by unfold b; ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos _).le

#check LeadingPair.hasSum_partition
#check LeadingPair.gaussianTerm_hasSum
#check LeadingPair.subtractedSum_gain
#check LeadingPair.detectionGain
#check gaussianResidual_small
#print axioms LeadingPair.hasSum_partition
#print axioms LeadingPair.gaussianTerm_hasSum
#print axioms LeadingPair.subtractedSum_gain
#print axioms LeadingPair.detectionGain
#print axioms gaussianResidual_small

end HilbertPolya.Spectral
