import Spectral.Maximizers

/-!
Detection §6.4. Sum over the original distinct parameters s with orders m s.
The strict lower set excludes every maximizer, including ties.
-/

noncomputable section
namespace HilbertPolya.Spectral

variable {Z : Set ℂ} {v P T δ D ρ γ : ℝ} {s : ℂ} {m : ℂ → ℕ}

/-- One term of the spectral sum before the overall minus sign. -/
def gaussianTerm (m : ℂ → ℕ) (v P T δ : ℝ) (s : ℂ) : ℂ :=
  let a := detectionAlpha s
  (m s : ℂ) * periodMultiplier P a *
    Complex.exp (T * (a + ((v / 2 : ℝ) : ℂ) * a ^ 2) + δ * a)

def gaussianWeight (m : ℂ → ℕ) (v : ℝ) (s : ℂ) : ℝ :=
  (m s : ℝ) * Real.exp (gaussianRate v (detectionAlpha s))

def belowRate (Z : Set ℂ) (v ρ : ℝ) : Set ℂ :=
  {s ∈ Z | gaussianRate v (detectionAlpha s) < ρ}

private theorem shifted_strip (hs : |s.im| ≤ 1 / 2) :
    -1 ≤ (detectionAlpha s).re ∧ (detectionAlpha s).re ≤ 0 := by
  rw [detectionAlpha_re]
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  constructor <;> linarith only [hl, hu]

theorem norm_gaussianTerm (m : ℂ → ℕ) (v P T δ : ℝ) (s : ℂ) :
    ‖gaussianTerm m v P T δ s‖ =
      (m s : ℝ) * ‖periodMultiplier P (detectionAlpha s)‖ *
        Real.exp (T * gaussianRate v (detectionAlpha s) + δ * (detectionAlpha s).re) := by
  simp only [gaussianTerm, norm_mul, Complex.norm_natCast, Complex.norm_exp, Complex.add_re,
    Complex.re_ofReal_mul, gaussianRate_eq_re]

/-- Retain one unit of time for summation. The rest uses a common rate cap c. -/
theorem norm_gaussianTerm_le {c : ℝ} (m : ℂ → ℕ) (hs : |s.im| ≤ 1 / 2)
    (hc : gaussianRate v (detectionAlpha s) ≤ c)
    (hP : 0 ≤ P) (hT : 1 ≤ T) (hδ : |δ| ≤ D) :
    ‖gaussianTerm m v P T δ s‖ ≤
      gaussianWeight m v s * (P * Real.exp (D - c)) * Real.exp (c * T) := by
  obtain ⟨hl, hu⟩ := shifted_strip hs
  have hshift : δ * (detectionAlpha s).re ≤ D := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl, hu.trans zero_le_one⟩)
      (abs_nonneg δ)).trans (by simpa using hδ)
  have he : T * gaussianRate v (detectionAlpha s) + δ * (detectionAlpha s).re ≤
      gaussianRate v (detectionAlpha s) + (D - c) + c * T := by
    linarith only [hshift, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hT)]
  rw [norm_gaussianTerm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (norm_periodMultiplier_le hP hu)
    (Nat.cast_nonneg (m s))) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le
      (mul_nonneg (Nat.cast_nonneg _) hP)).trans_eq ?_
  rw [Real.exp_add, Real.exp_add, gaussianWeight]
  ring

private theorem bound_series {ι : Type} {f : ι → ℂ} {g : ι → ℝ}
    {C R : ℝ} (hs : Summable g) (h : ∀ s, ‖f s‖ ≤ g s * C * R) :
    Summable (fun s => ‖f s‖) ∧ (∑' s, ‖f s‖) ≤ (∑' s, g s) * C * R := by
  have hb := (hs.mul_right C).mul_right R
  have ha : Summable fun s => ‖f s‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hb
  refine ⟨ha, (ha.tsum_le_tsum h hb).trans_eq ?_⟩
  rw [tsum_mul_right, tsum_mul_right]

/-- Absolute remainder estimate, including the empty case. The coefficient
is independent of T and δ and works for either period P ≥ 0. -/
theorem gaussianRemainder_le (strip : ∀ s ∈ Z, |s.im| ≤ 1 / 2)
    (gap : ∀ s ∈ Z, gaussianRate v (detectionAlpha s) < ρ →
      gaussianRate v (detectionAlpha s) ≤ ρ - γ)
    (hsum : Summable fun s : Z => gaussianWeight m v s)
    (hP : 0 ≤ P) (hT : 1 ≤ T) (hδ : |δ| ≤ D) :
    Summable (fun s : belowRate Z v ρ => ‖gaussianTerm m v P T δ s‖) ∧
    (∑' s : belowRate Z v ρ, ‖gaussianTerm m v P T δ s‖) ≤
      (∑' s : belowRate Z v ρ, gaussianWeight m v s) *
        (P * Real.exp (D - (ρ - γ))) * Real.exp ((ρ - γ) * T) := by
  let i : belowRate Z v ρ → Z := fun s => ⟨s.val, s.property.1⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun z : Z => z.val) h)
  have hs : Summable fun s : belowRate Z v ρ => gaussianWeight m v s :=
    hsum.comp_injective (i := i) hi
  refine bound_series (f := fun s : belowRate Z v ρ => gaussianTerm m v P T δ s)
    (C := P * Real.exp (D - (ρ - γ))) (R := Real.exp ((ρ - γ) * T)) hs ?_
  intro s
  exact norm_gaussianTerm_le m (strip s s.property.1)
    (gap s s.property.1 s.property.2) hP hT hδ

private theorem rate_bound (hv : 0 < v) (hs : |s.im| ≤ 1 / 2) :
    gaussianRate v (detectionAlpha s) ≤ v / 2 - v / 2 * |s.re| ^ 2 := by
  obtain ⟨hl, hu⟩ := shifted_strip hs
  have hsq : (detectionAlpha s).re ^ 2 ≤ 1 := by nlinarith only [hl, hu]
  rw [gaussianRate, detectionAlpha_im, sq_abs]
  linarith only [hu, mul_le_mul_of_nonneg_left hsq (half_pos hv).le]

/-- The p = 2 case of the second estimate in (count) suffices. -/
theorem summable_gaussianWeight (hv : 0 < v) (strip : ∀ s ∈ Z, |s.im| ≤ 1 / 2)
    (count : Summable fun s : Z => (m s : ℝ) / (1 + |s.val.re|) ^ 2) :
    Summable fun s : Z => gaussianWeight m v s := by
  refine Summable.of_nonneg_of_le (fun s => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    ?_ (count.mul_right ((2 + 4 / v) * Real.exp (v / 2)))
  intro s
  have h := Real.exp_le_exp.mpr (rate_bound hv (strip s s.property))
  rw [Real.exp_sub] at h
  have ha := Real.add_one_le_exp (v / 2 * |s.val.re| ^ 2)
  have hb : (1 + |s.val.re|) ^ 2 ≤ (2 + 4 / v) * Real.exp (v / 2 * |s.val.re| ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
    field_simp
    nlinarith only [hv, mul_nonneg hv.le (sq_nonneg (1 - |s.val.re|)),
      mul_nonneg (sq_nonneg v) (sq_nonneg |s.val.re|)]
  unfold gaussianWeight
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (m s))).trans ?_
  rw [div_mul_eq_mul_div (m s : ℝ), ← mul_div_assoc (m s : ℝ), div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  convert mul_le_mul_of_nonneg_left hb
    (mul_nonneg (Nat.cast_nonneg (m s) : 0 ≤ (m s : ℝ)) (Real.exp_pos (v / 2)).le) using 1
  ring

/-- A finite-subsum version of the radial order count. It allows an arbitrary
starting radius L₀ and needs no enumeration or finiteness instance. -/
def RadialOrderBound (Z : Set ℂ) (m : ℂ → ℕ) : Prop :=
  ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L : ℝ, L₀ ≤ L → ∀ u : Finset Z,
    (∀ s ∈ u, ‖s.val‖ ≤ L) → (∑ s ∈ u, (m s : ℝ)) ≤ C * L * Real.log (2 + L)

private def shell (s : ℂ) : ℕ := ⌊|s.re|⌋₊ + 1

private theorem shell_bounds (hv : 0 < v) (hs : |s.im| ≤ 1 / 2)
    {K : ℝ} (hK : 2 ≤ K) :
    1 ≤ (shell s : ℝ) ∧ ‖s‖ ≤ K * (shell s : ℝ) ∧
    gaussianRate v (detectionAlpha s) ≤ 3 * v / 2 + (shell s : ℝ) * (-(v / 2)) := by
  unfold shell
  push_cast
  have hn := Nat.cast_nonneg (α := ℝ) ⌊|s.re|⌋₊
  have hx := Nat.floor_le (abs_nonneg s.re)
  have hsq : (⌊|s.re|⌋₊ : ℝ) ≤ |s.re| ^ 2 + 1 := by
    nlinarith only [hx, sq_nonneg (|s.re| - 1 / 2)]
  refine ⟨by linarith only [hn], ?_, ?_⟩
  · linarith only [s.norm_le_abs_re_add_abs_im, Nat.lt_floor_add_one |s.re|, hs, hn,
      mul_le_mul_of_nonneg_right hK (add_nonneg hn zero_le_one)]
  · linarith only [rate_bound hv hs, mul_le_mul_of_nonneg_left hsq hv.le]

private theorem sum_shell_le (hv : 0 < v) (strip : ∀ s ∈ Z, |s.im| ≤ 1 / 2)
    {K C : ℝ} (hK : 2 ≤ K) (hC : 0 ≤ C)
    (count : ∀ L : ℝ, K ≤ L → ∀ u : Finset Z,
      (∀ s ∈ u, ‖s.val‖ ≤ L) → (∑ s ∈ u, (m s : ℝ)) ≤ C * L * Real.log (2 + L))
    (u : Finset Z) (n : ℕ) (hn : 1 ≤ (n : ℝ)) (hu : ∀ s ∈ u, shell s = n) :
    (∑ s ∈ u, gaussianWeight m v s) ≤
      (2 * C * K ^ 2 * Real.exp (3 * v / 2)) * ((n : ℝ) ^ 2 * Real.exp (-(v / 2)) ^ n) := by
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hL : K ≤ K * n := le_mul_of_one_le_right hK0 hn
  have hbound := count _ hL u (fun s hs => by
    rw [← hu s hs]
    exact (shell_bounds hv (strip s s.property) hK).2.1)
  have hlog : Real.log (2 + K * n) ≤ 2 * (K * n) := by
    linarith only [hK, hL, Real.log_le_sub_one_of_pos (show 0 < 2 + K * n by positivity)]
  let E := Real.exp (3 * v / 2 + n * (-(v / 2)))
  calc
    _ ≤ ∑ s ∈ u, (m s : ℝ) * E := by
      apply Finset.sum_le_sum
      intro s hs
      have h := (shell_bounds hv (strip s s.property) hK).2.2
      rw [hu s hs] at h
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (Nat.cast_nonneg _)
    _ ≤ C * (K * n) * (2 * (K * n)) * E := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hbound.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) (Real.exp_pos _).le
    _ = _ := by
      unfold E
      rw [Real.exp_add, Real.exp_nat_mul]
      ring

/-- The first estimate in (count) also suffices directly. On shell n use
radius K n with K at least 2 and at least the threshold in the count. -/
theorem RadialOrderBound.summable_gaussianWeight (count : RadialOrderBound Z m)
    (hv : 0 < v) (strip : ∀ s ∈ Z, |s.im| ≤ 1 / 2) :
    Summable fun s : Z => gaussianWeight m v s := by
  classical
  obtain ⟨C, L₀, hC, hcount⟩ := count
  let K := max 2 L₀
  have hK : 2 ≤ K := le_max_left _ _
  have hr : ‖Real.exp (-(v / 2))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_neg_of_pos (half_pos hv)
  have hsum := (summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left
    (2 * C * K ^ 2 * Real.exp (3 * v / 2))
  refine summable_of_sum_le (c := ∑' n : ℕ,
    (2 * C * K ^ 2 * Real.exp (3 * v / 2)) * ((n : ℝ) ^ 2 * Real.exp (-(v / 2)) ^ n))
    (fun s => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) ?_
  intro u
  let f : Z → ℕ := fun s => shell s
  refine le_trans ?_ (hsum.sum_le_tsum (u.image f) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := u.image f)
    (fun _ h => Finset.mem_image_of_mem f h)]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hn
  exact sum_shell_le hv strip hK hC
    (fun L hL => hcount L ((le_max_right _ _).trans hL)) _ _
    (shell_bounds hv (strip s s.property) hK).1 (fun _ h => (Finset.mem_filter.mp h).2)

/-- Starting with the shifted leading pair selected in Maximizers, a single
positive gap works before the period or the shift interval is chosen. -/
theorem LeadingPair.gaussianRemainder {a : ℂ}
    (lead : LeadingPair (detectionAlpha '' Z) v a)
    (strip : ∀ s ∈ Z, |s.im| ≤ 1 / 2)
    (hsum : Summable fun s : Z => gaussianWeight m v s) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ P : ℝ, 0 ≤ P → ∀ D : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : ℝ, 1 ≤ T → ∀ δ : ℝ, |δ| ≤ D →
        Summable (fun s : belowRate Z v (gaussianRate v a) => ‖gaussianTerm m v P T δ s‖) ∧
        ‖∑' s : belowRate Z v (gaussianRate v a), gaussianTerm m v P T δ s‖ ≤
          C * Real.exp ((gaussianRate v a - γ) * T) := by
  obtain ⟨γ, hγ, gap⟩ := lead.gap
  refine ⟨γ, hγ, ?_⟩
  intro P hP D
  refine ⟨(∑' s : belowRate Z v (gaussianRate v a), gaussianWeight m v s) *
    (P * Real.exp (D - (gaussianRate v a - γ))), ?_, ?_⟩
  · exact mul_nonneg (tsum_nonneg fun s => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg hP (Real.exp_pos _).le)
  intro T hT δ hδ
  obtain ⟨ha, hb⟩ := gaussianRemainder_le (ρ := gaussianRate v a) (γ := γ) strip
    (fun s hs => gap _ ⟨s, hs, rfl⟩) hsum hP hT hδ
  exact ⟨ha, (norm_tsum_le_tsum_norm ha).trans hb⟩

/-- Uniform little-o in §6.4, in epsilon form with T real. The counting
bound and the strip supply the absolute summability input above. -/
theorem LeadingPair.gaussianRemainder_small {a : ℂ}
    (lead : LeadingPair (detectionAlpha '' Z) v a)
    (hv : 0 < v) (strip : ∀ s ∈ Z, |s.im| ≤ 1 / 2) (count : RadialOrderBound Z m)
    (hP : 0 ≤ P) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in Filter.atTop, ∀ δ : ℝ, |δ| ≤ D →
      ‖∑' s : belowRate Z v (gaussianRate v a), gaussianTerm m v P T δ s‖ <
        ε * Real.exp (gaussianRate v a * T) := by
  obtain ⟨γ, hγ, h⟩ := lead.gaussianRemainder strip (count.summable_gaussianWeight hv strip)
  obtain ⟨C, _, hbound⟩ := h P hP D
  have hlim : Filter.Tendsto (fun T : ℝ => C * Real.exp (-(γ * T))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop hγ)).const_mul C
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hlim.eventually (gt_mem_nhds hε)]
    with T hT hsmall
  intro δ hδ
  refine lt_of_le_of_lt (hbound T hT δ hδ).2 ?_
  rw [show (gaussianRate v a - γ) * T = -(γ * T) + gaussianRate v a * T by ring,
    Real.exp_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)

#print axioms norm_gaussianTerm
#print axioms norm_gaussianTerm_le
#print axioms gaussianRemainder_le
#print axioms summable_gaussianWeight
#print axioms RadialOrderBound.summable_gaussianWeight
#print axioms LeadingPair.gaussianRemainder
#print axioms LeadingPair.gaussianRemainder_small

end HilbertPolya.Spectral
