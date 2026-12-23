import Spectral.GaussianRemainder

/-!
Detection §6.4, paper/detection.tex lines 310–345. Work on the original
distinct parameters s. Their shifted conjugate pair corresponds to s and
−conj s. The amplitude A_T(δ) is exactly the norm in norm_gaussianTerm.
-/

noncomputable section
namespace HilbertPolya.Spectral

open scoped ComplexConjugate
open Filter

variable {Z : Set ℂ} {v P : ℝ} {s t : ℂ} {m : ℂ → ℕ}

/-- All ties at the selected rate except the two selected parameters. -/
def tiedMaxima (Z : Set ℂ) (v : ℝ) (s : ℂ) : Set ℂ :=
  {t ∈ Z | gaussianRate v (detectionAlpha t) = gaussianRate v (detectionAlpha s) ∧
    t ≠ s ∧ t ≠ -conj s}

theorem LeadingPair.tiedMaxima_finite
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s)) :
    (tiedMaxima Z v s).Finite := by
  apply (lead.finite.preimage detectionAlpha_injective.injOn).subset
  exact fun t ht => ⟨⟨t, ht.1, rfl⟩, ht.2.1⟩

theorem LeadingPair.tiedMaxima_re_lt
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (ht : t ∈ tiedMaxima Z v s) :
    (detectionAlpha t).re < (detectionAlpha s).re := by
  refine lead.other_re_lt ⟨t, ht.1, rfl⟩ ht.2.1
    (fun h => ht.2.2.1 (detectionAlpha_injective h)) ?_
  intro h
  exact ht.2.2.2 (detectionAlpha_injective (h.trans (detectionAlpha_neg_conj s).symm))

/-- The coefficient left after removing the selected exponential.
It is independent of time, even when the selected real part is zero. -/
private def tiedCoeff (m : ℂ → ℕ) (P : ℝ) (s t : ℂ) (δ : ℝ) : ℝ :=
  (m t : ℝ) * ‖periodMultiplier P (detectionAlpha t)‖ *
    Real.exp (-(((detectionAlpha s).re - (detectionAlpha t).re) * δ))

private theorem tiedCoeff_sum_tendsto
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (m : ℂ → ℕ) (P : ℝ) :
    Tendsto (fun δ => ∑' t : tiedMaxima Z v s, tiedCoeff m P s t δ) atTop (nhds 0) := by
  let _ := lead.tiedMaxima_finite.fintype
  simp_rw [tsum_fintype]
  have h := tendsto_finsetSum (f := fun (t : tiedMaxima Z v s) δ => tiedCoeff m P s t δ)
    (a := fun _ => (0 : ℝ)) (x := atTop) Finset.univ (by
      intro t _
      have hgap := sub_pos.mpr (lead.tiedMaxima_re_lt t.property)
      simpa only [tiedCoeff, Function.comp_def, id_eq, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hgap)).const_mul
            ((m t : ℝ) * ‖periodMultiplier P (detectionAlpha t)‖))
  simpa only [Finset.sum_const_zero] using h

/-- One positive shift threshold works for every real T. The comparison
is with a single member of the selected pair, before taking real parts. -/
theorem LeadingPair.tiedMaxima_small
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (hm : 0 < m s) (hP : periodMultiplier P (detectionAlpha s) ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, d ≤ δ → ∀ T : ℝ,
      (∑' t : tiedMaxima Z v s, ‖gaussianTerm m v P T δ t‖) ≤
        ‖gaussianTerm m v P T δ s‖ / 4 := by
  have hpos : 0 < (m s : ℝ) * ‖periodMultiplier P (detectionAlpha s)‖ / 4 :=
    div_pos (mul_pos (Nat.cast_pos.mpr hm) (norm_pos_iff.mpr hP)) (by norm_num)
  obtain ⟨d, hd⟩ := eventually_atTop.mp
    ((tiedCoeff_sum_tendsto lead m P).eventually (gt_mem_nhds hpos))
  refine ⟨max 1 d, lt_of_lt_of_le one_pos (le_max_left _ _), fun δ hδ T => ?_⟩
  let E := Real.exp (T * gaussianRate v (detectionAlpha s) + δ * (detectionAlpha s).re)
  calc
    _ = (∑' t : tiedMaxima Z v s, tiedCoeff m P s t δ) * E := by
      rw [← tsum_mul_right]
      apply tsum_congr
      intro t
      rw [norm_gaussianTerm, t.property.2.1, tiedCoeff, mul_assoc _ (Real.exp _) E]
      unfold E
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ (m s : ℝ) * ‖periodMultiplier P (detectionAlpha s)‖ / 4 * E :=
      mul_le_mul_of_nonneg_right (hd δ ((le_max_right _ _).trans hδ)).le (Real.exp_pos _).le
    _ = _ := by rw [norm_gaussianTerm, div_mul_eq_mul_div]

/-- Pass from absolute values to the actual complex remainder. -/
theorem LeadingPair.norm_tiedMaxima_le
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (m : ℂ → ℕ) (P T δ : ℝ) :
    ‖∑' t : tiedMaxima Z v s, gaussianTerm m v P T δ t‖ ≤
      ∑' t : tiedMaxima Z v s, ‖gaussianTerm m v P T δ t‖ := by
  let _ := lead.tiedMaxima_finite.fintype
  rw [tsum_fintype, tsum_fintype]
  exact norm_sum_le _ _

/-- The prime is chosen once for the pair, before the shift and time. -/
theorem LeadingPair.tiedMaxima_twoPeriods
    (lead : LeadingPair (detectionAlpha '' Z) v (detectionAlpha s))
    (hm : 0 < m s) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ r : ℕ, (r = p ∨ r = q) ∧ r.Prime ∧ periodMultiplier (Real.log r) (detectionAlpha s) ≠ 0 ∧
      ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, d ≤ δ → ∀ T : ℝ,
        (∑' t : tiedMaxima Z v s, ‖gaussianTerm m v (Real.log r) T δ t‖) ≤
          ‖gaussianTerm m v (Real.log r) T δ s‖ / 4 := by
  obtain ⟨r, hr, hprime, hP⟩ := twoPeriods_integral hp hq hpq (detectionAlpha s)
  exact ⟨r, hr, hprime, hP, lead.tiedMaxima_small hm (P := Real.log r) hP⟩

#check LeadingPair.tiedMaxima_small
#check LeadingPair.tiedMaxima_twoPeriods
#print axioms LeadingPair.tiedMaxima_finite
#print axioms LeadingPair.tiedMaxima_re_lt
#print axioms LeadingPair.tiedMaxima_small
#print axioms LeadingPair.norm_tiedMaxima_le
#print axioms LeadingPair.tiedMaxima_twoPeriods

end HilbertPolya.Spectral
