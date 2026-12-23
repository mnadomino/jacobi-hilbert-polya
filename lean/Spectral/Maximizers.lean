import Spectral.TwoPeriods
import Mathlib.Tactic.Linarith

/-!
Detection §6.4. The set A consists of distinct shifted parameters α = i s - 1/2.
Orders are carried separately. No summability or prime estimate enters selection.
-/

noncomputable section
namespace HilbertPolya.Spectral

open scoped ComplexConjugate

/-- Real part of the Gaussian exponent, at variance coefficient v. -/
def gaussianRate (v : ℝ) (a : ℂ) : ℝ :=
  a.re + v / 2 * (a.re ^ 2 - a.im ^ 2)

theorem gaussianRate_eq_re (v : ℝ) (a : ℂ) :
    gaussianRate v a = (a + ((v / 2 : ℝ) : ℂ) * a ^ 2).re := by
  simp [gaussianRate, pow_two, Complex.mul_re]

@[simp] theorem gaussianRate_conj (v : ℝ) (a : ℂ) :
    gaussianRate v (conj a) = gaussianRate v a := by
  simp [gaussianRate]

variable {A : Set ℂ} {v : ℝ}

/-- The frequency bound is uniform over the entire closed strip. -/
theorem gaussianRate_upper_finite (hv : 0 < v)
    (strip : ∀ a ∈ A, -1 ≤ a.re ∧ a.re ≤ 0)
    (bounded : ∀ R : ℝ, {a ∈ A | |a.im| ≤ R}.Finite) (c : ℝ) :
    {a ∈ A | c ≤ gaussianRate v a}.Finite := by
  have hv2 : 0 < v / 2 := half_pos hv
  apply (bounded (Real.sqrt ((v / 2 - c) / (v / 2)))).subset
  rintro a ⟨ha, hc⟩
  obtain ⟨hl, hu⟩ := strip a ha
  have hs : a.re ^ 2 ≤ 1 := by nlinarith only [hl, hu]
  refine ⟨ha, Real.le_sqrt_of_sq_le ?_⟩
  rw [sq_abs, le_div_iff₀ hv2]
  unfold gaussianRate at hc
  linarith only [hu, hc, mul_le_mul_of_nonneg_left hs hv2.le]

private theorem attained_of_finite_levels {B : Set ℂ} (hne : B.Nonempty)
    (f : ℂ → ℝ) (fin : ∀ c, {a ∈ B | c ≤ f a}.Finite) :
    ∃ a ∈ B, ∀ b ∈ B, f b ≤ f a := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ f (fin (f x)) ⟨x, hx, le_rfl⟩
  refine ⟨a, ha.1, fun b hb => ?_⟩
  rcases le_total (f x) (f b) with h | h
  · exact hmax b ⟨hb, h⟩
  · exact h.trans ha.2

/-- Apply attainment again to the strict lower set. The same positive gap
works for every lower term, even when there are infinitely many. -/
theorem gaussianRate_max_gap (hv : 0 < v) (hne : A.Nonempty)
    (strip : ∀ a ∈ A, -1 ≤ a.re ∧ a.re ≤ 0)
    (bounded : ∀ R : ℝ, {a ∈ A | |a.im| ≤ R}.Finite) :
    ∃ ρ : ℝ, {a ∈ A | gaussianRate v a = ρ}.Nonempty ∧
      {a ∈ A | gaussianRate v a = ρ}.Finite ∧
      (∀ a ∈ A, gaussianRate v a ≤ ρ) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ a ∈ A, gaussianRate v a < ρ → gaussianRate v a ≤ ρ - γ := by
  have fin := gaussianRate_upper_finite hv strip bounded
  obtain ⟨x, hx, hmax⟩ := attained_of_finite_levels hne _ fin
  let ρ := gaussianRate v x
  refine ⟨ρ, ⟨x, hx, rfl⟩, (fin ρ).subset ?_, hmax, ?_⟩
  · exact fun a ha => ⟨ha.1, ha.2.ge⟩
  let B := {a ∈ A | gaussianRate v a < ρ}
  by_cases h : B.Nonempty
  · obtain ⟨y, hy, hnext⟩ := attained_of_finite_levels h (gaussianRate v)
      (fun c => (fin c).subset fun _ ha => ⟨ha.1.1, ha.2⟩)
    refine ⟨ρ - gaussianRate v y, sub_pos.mpr hy.2, fun a ha hlt => ?_⟩
    rw [sub_sub_cancel]
    exact hnext a ⟨ha, hlt⟩
  · exact ⟨1, one_pos, fun a ha hlt => (h ⟨a, ha, hlt⟩).elim⟩

/-- At fixed real part the rate determines the imaginary square. -/
theorem eq_or_conj_of_gaussianRate {a b : ℂ} (hv : 0 < v)
    (hrate : gaussianRate v b = gaussianRate v a) (hr : b.re = a.re) :
    b = a ∨ b = conj a := by
  unfold gaussianRate at hrate
  rw [hr] at hrate
  have he := mul_left_cancel₀ (half_pos hv).ne' (add_left_cancel hrate)
  have hs : b.im ^ 2 = a.im ^ 2 := sub_right_inj.mp he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hi | hi
  · exact Or.inl (Complex.ext hr hi)
  · exact Or.inr (Complex.ext hr hi)

/-- The representative has positive frequency. Other maximizers are
permitted, but have strictly smaller real part than this pair. -/
structure LeadingPair (A : Set ℂ) (v : ℝ) (a : ℂ) : Prop where
  mem : a ∈ A
  conj_mem : conj a ∈ A
  pos : 0 < a.im
  finite : {b ∈ A | gaussianRate v b = gaussianRate v a}.Finite
  maximal : ∀ b ∈ A, gaussianRate v b ≤ gaussianRate v a
  gap : ∃ γ : ℝ, 0 < γ ∧ ∀ b ∈ A, gaussianRate v b < gaussianRate v a →
    gaussianRate v b ≤ gaussianRate v a - γ
  rightmost : ∀ b ∈ A, gaussianRate v b = gaussianRate v a → b.re ≤ a.re
  pair : ∀ b : ℂ, (b ∈ A ∧ gaussianRate v b = gaussianRate v a ∧ b.re = a.re) ↔
    b = a ∨ b = conj a

theorem LeadingPair.other_re_lt {a b : ℂ} (h : LeadingPair A v a)
    (hb : b ∈ A) (hrate : gaussianRate v b = gaussianRate v a)
    (hne : b ≠ a) (hne' : b ≠ conj a) : b.re < a.re :=
  (h.rightmost b hb hrate).lt_of_ne fun hr =>
    ((h.pair b).mp ⟨hb, hrate, hr⟩).elim hne hne'

theorem LeadingPair.unique {a b : ℂ} (ha : LeadingPair A v a)
    (hb : LeadingPair A v b) : b = a := by
  have he := le_antisymm (ha.maximal b hb.mem) (hb.maximal a ha.mem)
  have hr := le_antisymm (ha.rightmost b hb.mem he) (hb.rightmost a ha.mem he.symm)
  rcases (ha.pair b).mp ⟨hb.mem, he, hr⟩ with h | h
  · exact h
  · have hpos := hb.pos
    rw [h, Complex.conj_im] at hpos
    exact (not_lt_of_ge (neg_nonpos.mpr ha.pos.le) hpos).elim

/-- Choose the pair before choosing a prime. Symmetry concerns distinct
parameters, so the choice is independent of their orders. -/
theorem existsUnique_leadingPair (hv : 0 < v) (hne : A.Nonempty)
    (strip : ∀ a ∈ A, -1 ≤ a.re ∧ a.re ≤ 0)
    (bounded : ∀ R : ℝ, {a ∈ A | |a.im| ≤ R}.Finite)
    (symm : ∀ a ∈ A, conj a ∈ A) (nonreal : ∀ a ∈ A, a.im ≠ 0) :
    ∃! a, LeadingPair A v a := by
  obtain ⟨ρ, ht, hfin, hmax, hgap⟩ := gaussianRate_max_gap hv hne strip bounded
  obtain ⟨x, hx, hr⟩ := Set.exists_max_image _ Complex.re hfin ht
  obtain ⟨a, ha, hpos, he, hre⟩ :
      ∃ a ∈ A, 0 < a.im ∧ gaussianRate v a = ρ ∧ a.re = x.re := by
    rcases (nonreal x hx.1).lt_or_gt with hi | hi
    · exact ⟨conj x, symm x hx.1, by simpa using hi,
        (gaussianRate_conj v x).trans hx.2, rfl⟩
    · exact ⟨x, hx.1, hi, hx.2, rfl⟩
  have hlead : LeadingPair A v a := by
    refine ⟨ha, symm a ha, hpos, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he]
      exact hfin
    · rw [he]
      exact hmax
    · rw [he]
      exact hgap
    · exact fun b hb h => (hr b ⟨hb, h.trans he⟩).trans_eq hre.symm
    · intro b
      constructor
      · exact fun h => eq_or_conj_of_gaussianRate hv h.2.1 h.2.2
      · rintro (rfl | rfl)
        · exact ⟨ha, rfl, rfl⟩
        · exact ⟨symm a ha, gaussianRate_conj v a, rfl⟩
  exact ⟨a, hlead, fun _ hb => hlead.unique hb⟩

/-- A single positive-frequency representative works for every subsequent
choice of two distinct primes. The selected prime can depend on the pair. -/
theorem leadingPair_twoPeriods (hv : 0 < v) (hne : A.Nonempty)
    (strip : ∀ a ∈ A, -1 ≤ a.re ∧ a.re ≤ 0)
    (bounded : ∀ R : ℝ, {a ∈ A | |a.im| ≤ R}.Finite)
    (nonreal : ∀ a ∈ A, a.im ≠ 0) (m : ℂ → ℕ)
    (symm : ∀ a ∈ A, conj a ∈ A ∧ m (conj a) = m a) :
    ∃! a, LeadingPair A v a ∧ m (conj a) = m a ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
        ∃ r : ℕ, (r = p ∨ r = q) ∧ r.Prime ∧ periodMultiplier (Real.log r) a ≠ 0 := by
  obtain ⟨a, ha, hu⟩ := existsUnique_leadingPair hv hne strip bounded
    (fun b hb => (symm b hb).1) nonreal
  exact ⟨a, ⟨ha, (symm a ha.mem).2, fun _ _ hp hq hpq => twoPeriods_integral hp hq hpq a⟩,
    fun b hb => hu b hb.1⟩

/-- The shift for the positive Fourier sign in §6.4. -/
def detectionAlpha (s : ℂ) : ℂ := Complex.I * s - ((1 / 2 : ℝ) : ℂ)

theorem detectionAlpha_re (s : ℂ) : (detectionAlpha s).re = -s.im - 1 / 2 := by
  simp only [detectionAlpha, Complex.sub_re, Complex.I_mul_re, Complex.ofReal_re]

theorem detectionAlpha_im (s : ℂ) : (detectionAlpha s).im = s.re := by
  simp only [detectionAlpha, Complex.sub_im, Complex.I_mul_im, Complex.ofReal_im, sub_zero]

theorem detectionAlpha_neg_conj (s : ℂ) : detectionAlpha (-conj s) = conj (detectionAlpha s) := by
  apply Complex.ext <;> simp [detectionAlpha_re, detectionAlpha_im]

theorem detectionAlpha_injective : Function.Injective detectionAlpha := by
  intro s t h
  unfold detectionAlpha at h
  exact mul_left_cancel₀ Complex.I_ne_zero (sub_left_inj.mp h)

/-- The same conclusion on the original set of distinct s. The order
function is evaluated only there. The two symmetries compose to give
the companion -conj s, including when the shifted real part is zero. -/
theorem shifted_leadingPair_twoPeriods {Z : Set ℂ} (hv : 0 < v) (hne : Z.Nonempty)
    (strip : ∀ s ∈ Z, |s.im| ≤ 1 / 2)
    (bounded : ∀ R : ℝ, {s ∈ Z | |s.re| ≤ R}.Finite)
    (offAxis : ∀ s ∈ Z, s.re ≠ 0) (m : ℂ → ℕ) (orders : ∀ s ∈ Z, 0 < m s)
    (neg : ∀ s ∈ Z, -s ∈ Z ∧ m (-s) = m s)
    (conjugate : ∀ s ∈ Z, conj s ∈ Z ∧ m (conj s) = m s) :
    ∃! s, s ∈ Z ∧ LeadingPair (detectionAlpha '' Z) v (detectionAlpha s) ∧
      -conj s ∈ Z ∧ 0 < m s ∧ m (-conj s) = m s ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
        ∃ r : ℕ, (r = p ∨ r = q) ∧ r.Prime ∧
          periodMultiplier (Real.log r) (detectionAlpha s) ≠ 0 := by
  have symm : ∀ a ∈ detectionAlpha '' Z, conj a ∈ detectionAlpha '' Z := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨-conj s, (neg _ (conjugate s hs).1).1, detectionAlpha_neg_conj s⟩
  have hstrip : ∀ a ∈ detectionAlpha '' Z, -1 ≤ a.re ∧ a.re ≤ 0 := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hl, hu⟩ := abs_le.mp (strip s hs)
    rw [detectionAlpha_re]
    constructor <;> linarith only [hl, hu]
  have hfin : ∀ R : ℝ, {a ∈ detectionAlpha '' Z | |a.im| ≤ R}.Finite := by
    intro R
    apply ((bounded R).image detectionAlpha).subset
    rintro _ ⟨⟨s, hs, rfl⟩, h⟩
    rw [detectionAlpha_im] at h
    exact ⟨s, ⟨hs, h⟩, rfl⟩
  have hnr : ∀ a ∈ detectionAlpha '' Z, a.im ≠ 0 := by
    rintro _ ⟨s, hs, rfl⟩
    rw [detectionAlpha_im]
    exact offAxis s hs
  obtain ⟨a, ha, hu⟩ := existsUnique_leadingPair hv (hne.image detectionAlpha)
    hstrip hfin symm hnr
  obtain ⟨s, hs, rfl⟩ := ha.mem
  obtain ⟨hc, hmc⟩ := conjugate s hs
  obtain ⟨hn, hmn⟩ := neg _ hc
  exact ⟨s, ⟨hs, ha, hn, orders s hs, hmn.trans hmc,
    fun _ _ hp hq hpq => twoPeriods_integral hp hq hpq (detectionAlpha s)⟩,
    fun _ ht => detectionAlpha_injective (hu _ ht.2.1)⟩

#print axioms gaussianRate_eq_re
#print axioms gaussianRate_conj
#print axioms gaussianRate_upper_finite
#print axioms gaussianRate_max_gap
#print axioms eq_or_conj_of_gaussianRate
#print axioms LeadingPair.other_re_lt
#print axioms LeadingPair.unique
#print axioms existsUnique_leadingPair
#print axioms leadingPair_twoPeriods
#print axioms detectionAlpha_re
#print axioms detectionAlpha_im
#print axioms detectionAlpha_neg_conj
#print axioms detectionAlpha_injective
#print axioms shifted_leadingPair_twoPeriods

end HilbertPolya.Spectral
