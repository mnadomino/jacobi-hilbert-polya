import Spectral.PairWave

/-!
Detection §6.4, lines 334–345. Allow one extra period so the first
complete turn can start at phase zero modulo 2π. The length bound
counts only the middle thirds of the following complete turns.
-/

noncomputable section
namespace HilbertPolya.Spectral

open MeasureTheory Set
open scoped Real

private theorem length_of_middle_thirds {x p : ℝ} (hp : 0 < p) {E : Set ℝ}
    (hE : ∀ i : ℕ, Icc (x + i * p + p / 3) (x + i * p + 2 * p / 3) ⊆ E)
    (k : ℕ) : k * (p / 3) ≤ volume.real (Icc x (x + k * p) ∩ E) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact measureReal_nonneg
  | succ k ih =>
    let A := Icc x (x + k * p) ∩ E
    let B := Icc (x + k * p + p / 3) (x + k * p + 2 * p / 3)
    have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb => by
      linarith only [ha.1.2, hb.1, hp]
    have hB : volume.real B = p / 3 := by
      unfold B
      rw [Real.volume_real_Icc_of_le (by linarith only [hp])]
      ring
    have hA : volume A ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    calc
      _ ≤ volume.real A + volume.real B := add_le_add ih hB.ge
      _ = volume.real (A ∪ B) :=
        (measureReal_union hd measurableSet_Icc hA measure_Icc_lt_top.ne).symm
      _ ≤ _ := by
        apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
        rintro δ (ha | hb)
        · exact ⟨⟨ha.1.1, by linarith only [ha.1.2, hp]⟩, ha.2⟩
        · exact ⟨⟨by linarith only [hb.1, hp, mul_nonneg (Nat.cast_nonneg k) hp.le],
            by linarith only [hb.2, hp]⟩, hE k hb⟩

/-- The bound holds for every starting phase, with one extra period for alignment. -/
theorem cos_phase_length {ω : ℝ} (hω : 0 < ω) (d θ : ℝ) (k : ℕ) :
    let p := 2 * π / ω
    k * (p / 3) ≤ volume.real
      {δ ∈ Icc d (d + (k + 1 : ℝ) * p) | Real.cos (θ + ω * δ) ≤ -(1 / 2)} := by
  intro p
  have hp : 0 < p := by unfold p; positivity
  have hperiod : ω * p = 2 * π := mul_div_cancel₀ _ hω.ne'
  obtain ⟨m, hx⟩ := (existsUnique_sub_zsmul_mem_Ico hp (-θ / ω) d).exists
  rw [zsmul_eq_mul] at hx
  let x := -θ / ω - m * p
  have hzero : θ + ω * x = (↑(-m) : ℝ) * (2 * π) := by
    unfold x
    rw [mul_sub, mul_div_cancel₀ _ hω.ne', Int.cast_neg, ← hperiod]
    ring
  let E := {δ : ℝ | Real.cos (θ + ω * δ) ≤ -(1 / 2)}
  have hE : ∀ i : ℕ, Icc (x + i * p + p / 3) (x + i * p + 2 * p / 3) ⊆ E := by
    intro i δ hδ
    apply cos_le_neg_half_on_turn (-m + i)
    rw [Int.cast_add, Int.cast_natCast]
    have hi : θ + ω * (x + i * p) = ((↑(-m) : ℝ) + i) * (2 * π) := by
      rw [add_mul, ← hzero, ← hperiod]
      ring
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hδ.1 hω.le, hi, hperiod]
    · linarith only [mul_le_mul_of_nonneg_left hδ.2 hω.le, hi, hperiod]
  apply (length_of_middle_thirds hp hE k).trans
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
  intro δ hδ
  have hx' : x < d + p := hx.2
  exact ⟨⟨hx.1.trans hδ.1.1, hδ.1.2.trans (by linarith only [hx'])⟩, hδ.2⟩

/-- The negative phase set used for the gain is measurable on each fixed interval. -/
theorem measurableSet_gaussianPhase (v P T d D : ℝ) (s : ℂ) :
    MeasurableSet {δ ∈ Icc d D | Real.cos (gaussianPhase v P T δ s) ≤ -(1 / 2)} := by
  have hc : Continuous (fun δ => Real.cos (gaussianPhase v P T δ s)) := by
    unfold gaussianPhase
    fun_prop
  exact measurableSet_Icc.inter (isClosed_le hc continuous_const).measurableSet

/-- Fix any left endpoint (in particular the positive cutoff for tied terms).
The right endpoint is chosen before time, with no restriction on the offset. -/
theorem gaussianPhase_length {s : ℂ} (hω : 0 < (detectionAlpha s).im) (v P d C : ℝ) :
    ∃ D : ℝ, d < D ∧ ∀ T : ℝ, C + 1 < volume.real
      {δ ∈ Icc d D | Real.cos (gaussianPhase v P T δ s) ≤ -(1 / 2)} := by
  let p := 2 * π / (detectionAlpha s).im
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + 1) / (p / 3))
  refine ⟨d + (k + 1 : ℝ) * p, lt_add_of_pos_right _ (by positivity), fun T => ?_⟩
  apply ((div_lt_iff₀ (by positivity : 0 < p / 3)).mp hk).trans_le
  let a := detectionAlpha s
  let θ := T * (a + ((v / 2 : ℝ) : ℂ) * a ^ 2).im + (periodMultiplier P a).arg
  have hphase (δ : ℝ) : gaussianPhase v P T δ s = θ + (detectionAlpha s).im * δ :=
    add_right_comm _ _ _
  simp only [hphase]
  exact cos_phase_length hω d θ k

#check cos_phase_length
#check measurableSet_gaussianPhase
#check gaussianPhase_length
#print axioms cos_phase_length
#print axioms measurableSet_gaussianPhase
#print axioms gaussianPhase_length

end HilbertPolya.Spectral
