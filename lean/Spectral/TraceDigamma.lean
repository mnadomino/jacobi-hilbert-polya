import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The digamma bound on the closed strip used in the trace contour shift. -/

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.CompactTrace.Digamma

section A
open Real Finset

theorem sum_inv_sq_le (N : ℕ) :
    ∑ j ∈ range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have key : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤ 2 / ((N : ℝ) + 1) - 2 / (((N + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [mul_nonneg hN hN, sq_nonneg ((N : ℝ) + 1)]
    linarith

theorem sum_inv_add_ge (u : ℝ) (hu : 0 ≤ u) (N : ℕ) :
    Real.log ((N : ℝ) + 1 + u) - Real.log (1 + u) ≤ ∑ j ∈ range N, 1 / ((j : ℝ) + 1 + u) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (0 : ℝ) < (N : ℝ) + 1 + u := by positivity
    have h2 : (0 : ℝ) < (N : ℝ) + 2 + u := by positivity
    have hl : Real.log ((N : ℝ) + 2 + u) - Real.log ((N : ℝ) + 1 + u) ≤ 1 / ((N : ℝ) + 1 + u) := by
      rw [← Real.log_div h2.ne' h1.ne']
      have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      have e : (N + 2 + u) / (N + 1 + u) - 1 = 1 / ((N : ℝ) + 1 + u) := by
        field_simp
        ring
      linarith
    push_cast
    have e2 : (N : ℝ) + 1 + 1 + u = (N : ℝ) + 2 + u := by ring
    rw [e2]
    linarith

theorem harm_le (N : ℕ) : ∑ j ∈ range N, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have hN : (0 : ℝ) < N := by exact_mod_cast h
      have h1 := Real.log_le_sub_one_of_pos (div_pos hN (by linarith : (0 : ℝ) < N + 1))
      have e : (N : ℝ) / (N + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by field_simp; ring
      rw [Real.log_div hN.ne' (by linarith)] at h1
      push_cast
      linarith
theorem sum_bound (u : ℝ) (hu : 0 ≤ u) (N : ℕ) :
    ∑ j ∈ range N, (1 + u) / (((j : ℝ) + 1) * ((j : ℝ) + 1 + u)) ≤ 3 + Real.log (1 + u) := by
  have e : ∀ j : ℕ, (1 + u) / (((j : ℝ) + 1) * ((j : ℝ) + 1 + u)) =
      1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 + u)) + (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1 + u)) := by
    intro j
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < (j : ℝ) + 1 + u := by positivity
    field_simp
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ j ∈ range N, 1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 + u)) ≤ 2 := by
    refine (sum_le_sum (fun j _ => ?_)).trans ((sum_inv_sq_le N).trans (by
      have : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
      linarith))
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [sq]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h2 : ∑ j ∈ range N, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log N := by
    exact harm_le N
  have h3 := sum_inv_add_ge u hu N
  have h4 : Real.log N ≤ Real.log ((N : ℝ) + 1 + u) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
  linarith


theorem approx_bound (s : ℂ) (hs1 : 1 / 4 ≤ s.re) (hs2 : s.re ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ‖(Real.log n : ℂ) - ∑ j ∈ range (n + 1), 1 / (s + j)‖ ≤ 26 + 8 * Real.log (1 + |s.im|) := by
  set u : ℝ := |s.im| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ∀ j : ℕ, s + (j : ℂ) ≠ 0 := by
    intro j h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  -- decomposition
  have hdec : (Real.log n : ℂ) - ∑ j ∈ range (n + 1), 1 / (s + j) =
      ((Real.log n - ∑ j ∈ range (n + 1), 1 / ((j : ℝ) + 1) : ℝ) : ℂ) +
        ∑ j ∈ range (n + 1), (s - 1) / (((j : ℂ) + 1) * (s + j)) := by
    have hterm : ∀ j : ℕ, 1 / (s + (j : ℂ)) = ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) -
        (s - 1) / (((j : ℂ) + 1) * (s + j)) := by
      intro j
      have hj : ((j : ℂ) + 1) ≠ 0 := by
        have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this]
        exact_mod_cast (by positivity : ((j : ℝ) + 1) ≠ 0)
      have := hne j
      push_cast
      field_simp
      ring
    rw [sum_congr rfl (fun j _ => hterm j), sum_sub_distrib]
    push_cast
    ring
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  -- first part
  have hA : ‖((Real.log n - ∑ j ∈ range (n + 1), 1 / ((j : ℝ) + 1) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := harm_le (n + 1)
    have h2 := sum_inv_add_ge 0 le_rfl (n + 1)
    simp only [add_zero, Real.log_one, sub_zero] at h2
    have h3 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log n + 1 := by
      have : Real.log ((n + 1 : ℕ) : ℝ) = Real.log n + Real.log ((n + 1 : ℕ) / n) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      have h4 : Real.log (((n + 1 : ℕ) : ℝ) / n) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n by positivity)
        have h5 : ((n + 1 : ℕ) : ℝ) / n - 1 ≤ 1 := by
          rw [div_sub_one (by positivity), div_le_one (by positivity)]
          push_cast; linarith
        linarith
      linarith
    have h6 : Real.log n ≤ Real.log (((n + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    push_cast at h1 h2 h3 h6
    constructor <;> linarith
  -- second part
  have hB : ‖∑ j ∈ range (n + 1), (s - 1) / (((j : ℂ) + 1) * (s + j))‖ ≤
      8 * (3 + Real.log (1 + u)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ range (n + 1), ‖(s - 1) / (((j : ℂ) + 1) * (s + j))‖ ≤
        8 * ((1 + u) / (((j : ℝ) + 1) * ((j : ℝ) + 1 + u))) := by
      intro j _
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hnum : ‖s - 1‖ ≤ 1 + u := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have : |(s - 1).re| ≤ 1 := by
          rw [abs_le]; simp; constructor <;> linarith
        have h2 : |(s - 1).im| = u := by simp [hu]
        linarith
      have hden : ((j : ℝ) + 1 + u) / 8 ≤ ‖s + j‖ := by
        have h1 : u ≤ ‖s + j‖ := by
          have := Complex.abs_im_le_norm (s + j)
          simpa [hu] using this
        have h2 : (j : ℝ) + 1 / 4 ≤ ‖s + j‖ := by
          have := Complex.re_le_norm (s + j)
          simp at this
          linarith
        linarith
      have hpos : (0 : ℝ) < ((j : ℝ) + 1 + u) / 8 := by positivity
      have hn1 : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
        have : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [norm_div, norm_mul, hn1]
      have hd : 0 < ((j : ℝ) + 1) * ((j : ℝ) + 1 + u) / 8 := by positivity
      calc ‖s - 1‖ / (((j : ℝ) + 1) * ‖s + j‖)
          ≤ (1 + u) / (((j : ℝ) + 1) * (((j : ℝ) + 1 + u) / 8)) := by
            apply div_le_div₀ (by positivity) hnum (by positivity)
            exact mul_le_mul_of_nonneg_left hden (by positivity)
        _ = 8 * ((1 + u) / (((j : ℝ) + 1) * ((j : ℝ) + 1 + u))) := by
            field_simp
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_bound u hu0 (n + 1)) (by norm_num)
  linarith

end A

section B
open MeasureTheory Set Filter Topology Complex Finset

/-- Defect of the Euler approximant integrand. -/
def Gn (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) - Set.indicator (Ioc 0 (n : ℝ)) (fun x : ℝ => (1 - x / n) ^ n) x

theorem Gn_nonneg (n : ℕ) {x : ℝ} (_hx : 0 < x) : 0 ≤ Gn n x := by
  unfold Gn
  by_cases h : x ∈ Ioc 0 (n : ℝ)
  · rw [indicator_of_mem h]
    exact sub_nonneg.mpr (Real.one_sub_div_pow_le_exp_neg h.2)
  · rw [indicator_of_notMem h]
    simp [(Real.exp_pos _).le]

theorem gamma_sub_seq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn (fun x : ℝ => (Gn n x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) ∧
    Gamma s - GammaSeq s n = ∫ x in Ioi (0 : ℝ), (Gn n x : ℂ) * (x : ℂ) ^ (s - 1) := by
  have hI : IntegrableOn (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) :=
    Complex.GammaIntegral_convergent hs
  have hJ : IntegrableOn (indicator (Ioc 0 (n : ℝ))
      (fun x : ℝ => (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff (measurableSet_Ioc : MeasurableSet (Ioc (_ : ℝ) _)),
      IntegrableOn, Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self, ← IntegrableOn,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ n)]
    apply IntervalIntegrable.continuousOn_mul
    · refine intervalIntegral.intervalIntegrable_cpow' ?_
      rwa [sub_re, one_re, ← zero_sub, sub_lt_sub_iff_right]
    · fun_prop
  have e : ∀ x : ℝ, (Gn n x : ℂ) * (x : ℂ) ^ (s - 1) =
      ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) -
        indicator (Ioc 0 (n : ℝ))
          (fun x : ℝ => (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) x := by
    intro x
    unfold Gn
    by_cases h : x ∈ Ioc 0 (n : ℝ)
    · rw [indicator_of_mem h, indicator_of_mem h]
      push_cast
      ring
    · rw [indicator_of_notMem h, indicator_of_notMem h]
      push_cast
      ring
  have hfun : (fun x : ℝ => (Gn n x : ℂ) * (x : ℂ) ^ (s - 1)) = fun x : ℝ =>
      ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) -
        indicator (Ioc 0 (n : ℝ))
          (fun x : ℝ => (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) x := funext e
  refine ⟨by rw [hfun]; exact hI.sub hJ, ?_⟩
  rw [hfun, integral_sub hI hJ, Gamma_eq_integral hs, GammaIntegral,
    GammaSeq_eq_approx_Gamma_integral hs hn,
    MeasureTheory.integral_indicator (measurableSet_Ioc : MeasurableSet (Ioc (_ : ℝ) _)),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n),
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]

/-- Real-parameter version: the defect integral is a nonnegative real integral. -/
theorem real_defect {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn (fun x : ℝ => Gn n x * x ^ (c - 1)) (Ioi 0) ∧
    ‖Gamma (c : ℂ) - GammaSeq (c : ℂ) n‖ = ∫ x in Ioi (0 : ℝ), Gn n x * x ^ (c - 1) := by
  have hc' : 0 < (c : ℂ).re := by simpa using hc
  obtain ⟨hI, he⟩ := gamma_sub_seq hc' hn
  have hpt : ∀ x ∈ Ioi (0 : ℝ), (Gn n x : ℂ) * (x : ℂ) ^ ((c : ℂ) - 1) =
      ((Gn n x * x ^ (c - 1) : ℝ) : ℂ) := by
    intro x hx
    have hx' : 0 ≤ x := le_of_lt hx
    rw [Complex.ofReal_mul]
    congr 1
    have := Complex.ofReal_cpow hx' (c - 1)
    exact_mod_cast this.symm
  have hI' : IntegrableOn (fun x : ℝ => ((Gn n x * x ^ (c - 1) : ℝ) : ℂ)) (Ioi 0) :=
    hI.congr_fun hpt measurableSet_Ioi
  have hR : IntegrableOn (fun x : ℝ => Gn n x * x ^ (c - 1)) (Ioi 0) := by
    have := hI'.re
    simpa using this
  refine ⟨hR, ?_⟩
  rw [he, setIntegral_congr_fun measurableSet_Ioi hpt, integral_complex_ofReal]
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply abs_of_nonneg
  apply setIntegral_nonneg measurableSet_Ioi
  intro x hx
  exact mul_nonneg (Gn_nonneg n hx) (Real.rpow_nonneg (le_of_lt hx) _)

theorem gamma_seq_err {a b : ℝ} (ha : 0 < a) {s : ℂ} (h1 : a ≤ s.re) (h2 : s.re ≤ b) {n : ℕ}
    (hn : n ≠ 0) :
    ‖Gamma s - GammaSeq s n‖ ≤ ‖Gamma (a : ℂ) - GammaSeq (a : ℂ) n‖ +
      ‖Gamma (b : ℂ) - GammaSeq (b : ℂ) n‖ := by
  have hb : 0 < b := lt_of_lt_of_le ha (h1.trans h2)
  have hs : 0 < s.re := lt_of_lt_of_le ha h1
  obtain ⟨hI, he⟩ := gamma_sub_seq hs hn
  obtain ⟨hRa, ea⟩ := real_defect ha hn
  obtain ⟨hRb, eb⟩ := real_defect hb hn
  rw [ea, eb, ← integral_add hRa hRb, he]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on hI.norm (hRa.add hRb) measurableSet_Ioi ?_
  intro x hx
  have hx0 : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Gn_nonneg n hx0),
    norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Gn_nonneg n hx0)
  rcases le_total x 1 with hx1 | hx1
  · have : x ^ (s.re - 1) ≤ x ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
    have : 0 ≤ x ^ (b - 1) := Real.rpow_nonneg hx0.le _
    linarith
  · have : x ^ (s.re - 1) ≤ x ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have : 0 ≤ x ^ (a - 1) := Real.rpow_nonneg hx0.le _
    linarith

/-- Euler's approximants converge locally uniformly on the right half plane. -/
theorem gammaSeq_tlu :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => GammaSeq s n) Gamma atTop
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨xa, hxa, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨xb, hxb, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
  have ha : 0 < xa.re := hKU hxa
  set a := xa.re
  set b := xb.re
  have ta := GammaSeq_tendsto_Gamma (a : ℂ)
  have tb := GammaSeq_tendsto_Gamma (b : ℂ)
  have ta' := (tendsto_iff_norm_sub_tendsto_zero.mp ta)
  have tb' := (tendsto_iff_norm_sub_tendsto_zero.mp tb)
  have ea := (ta'.eventually (gt_mem_nhds (half_pos hε)))
  have eb := (tb'.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [ea, eb, eventually_ne_atTop 0] with n hna hnb hn0
  intro s hs
  have h1 : a ≤ s.re := hmin hs
  have h2 : s.re ≤ b := hmax hs
  rw [dist_eq_norm]
  have h3 := gamma_seq_err ha h1 h2 hn0
  have hna' : ‖Gamma (a : ℂ) - GammaSeq (a : ℂ) n‖ < ε / 2 := by
    rw [norm_sub_rev]; exact hna
  have hnb' : ‖Gamma (b : ℂ) - GammaSeq (b : ℂ) n‖ < ε / 2 := by
    rw [norm_sub_rev]; exact hnb
  linarith

theorem gammaSeq_logDeriv {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    deriv (fun z : ℂ => GammaSeq z n) s / GammaSeq s n =
      (Real.log n : ℂ) - ∑ j ∈ range (n + 1), 1 / (s + j) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hne : ∀ j : ℕ, s + (j : ℂ) ≠ 0 := by
    intro j h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hfun : (fun z : ℂ => GammaSeq z n) =
      (fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ)) / (fun z : ℂ => ∏ j ∈ range (n + 1), (z + j)) := by
    funext z
    rfl
  have hpow : HasDerivAt (fun z : ℂ => (n : ℂ) ^ z) ((n : ℂ) ^ s * Complex.log n) s := by
    simpa using (hasDerivAt_id s).const_cpow (Or.inl hn0)
  have hpowd : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ)) s :=
    (hpow.differentiableAt).mul_const _
  have hprodd : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ range (n + 1), (z + j)) s := by
    apply DifferentiableAt.fun_finsetProd
    intro j _
    fun_prop
  have hfact : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpne : (n : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  have hprne : ∏ j ∈ range (n + 1), (s + (j : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun j _ => hne j)
  have hld := logDeriv_div (f := fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ))
    (g := fun z : ℂ => ∏ j ∈ range (n + 1), (z + j)) s (mul_ne_zero hpne hfact) hprne hpowd hprodd
  rw [← hfun] at hld
  have h1 : logDeriv (fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ)) s = Complex.log n := by
    rw [logDeriv_mul_const s _ hfact, logDeriv_apply, hpow.deriv]
    field_simp
  have h2 : logDeriv (fun z : ℂ => ∏ j ∈ range (n + 1), (z + j)) s =
      ∑ j ∈ range (n + 1), 1 / (s + j) := by
    have := logDeriv_fun_prod (s := range (n + 1)) (f := fun (j : ℕ) (z : ℂ) => z + j) (x := s)
      (fun j _ => hne j) (fun j _ => by fun_prop)
    rw [this]
    refine sum_congr rfl fun j _ => ?_
    rw [logDeriv_apply]
    simp
  rw [h1, h2, logDeriv_apply] at hld
  rw [hld]
  congr 1
  rw [Complex.ofReal_log (Nat.cast_nonneg n)]
  simp

theorem digamma_limit {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => (Real.log n : ℂ) - ∑ j ∈ range (n + 1), 1 / (s + j)) atTop
      (𝓝 (digamma s)) := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hdiff : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun z : ℂ => GammaSeq z n) {z : ℂ | 0 < z.re} := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    intro z hz
    have hz' : 0 < z.re := hz
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hne : ∀ j : ℕ, z + (j : ℂ) ≠ 0 := by
      intro j h
      have := congrArg Complex.re h
      simp at this
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (Nat.factorial n : ℂ)) z :=
      (((hasDerivAt_id z).const_cpow (Or.inl hn0)).differentiableAt).mul_const _
    have hprodd : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ range (n + 1), (z + j)) z := by
      apply DifferentiableAt.fun_finsetProd
      intro j _
      fun_prop
    have hprne : ∏ j ∈ range (n + 1), (z + (j : ℂ)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun j _ => hne j)
    exact (hpow.div hprodd hprne).differentiableWithinAt
  have htlu := gammaSeq_tlu
  have hl := (htlu.deriv hdiff hU).tendsto_at (show s ∈ {z : ℂ | 0 < z.re} from hs)
  have hg := htlu.tendsto_at (show s ∈ {z : ℂ | 0 < z.re} from hs)
  have hq := hl.div hg (Complex.Gamma_ne_zero_of_re_pos hs)
  have hdig : digamma s = deriv Gamma s / Gamma s := by
    rw [digamma_def, logDeriv_apply]
  rw [hdig]
  refine hq.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact gammaSeq_logDeriv hs hn

end B

/-- Logarithmic growth of the digamma function on the strip: for 1/2 <= Re w <= 2,
‖ψ(w/2)‖ ≤ 50 log(2+‖w‖). -/
theorem digamma_strip_bound (w : ℂ) (h1 : 1 / 2 ≤ w.re) (h2 : w.re ≤ 2) :
    ‖Complex.digamma (w / 2)‖ ≤ 50 * Real.log (2 + ‖w‖) := by
  set s : ℂ := w / 2 with hs
  have hre : s.re = w.re / 2 := by simp [hs]
  have him : s.im = w.im / 2 := by simp [hs]
  have hs0 : 0 < s.re := by rw [hre]; linarith
  have hlim := (digamma_limit hs0).norm
  have hle : ‖Complex.digamma s‖ ≤ 26 + 8 * Real.log (1 + |s.im|) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact approx_bound s (by rw [hre]; linarith) (by rw [hre]; linarith) n hn
  have hL2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hLw : Real.log 2 ≤ Real.log (2 + ‖w‖) :=
    Real.log_le_log (by norm_num) (by linarith [norm_nonneg w])
  have himw : |s.im| ≤ ‖w‖ := by
    rw [him, abs_div]
    have := Complex.abs_im_le_norm w
    have h3 : |w.im| / |(2 : ℝ)| ≤ |w.im| := by
      rw [abs_two]; linarith [abs_nonneg w.im]
    linarith
  have hlog1 : Real.log (1 + |s.im|) ≤ Real.log (2 + ‖w‖) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

end HilbertPolya.Spectral.CompactTrace.Digamma

#print axioms HilbertPolya.Spectral.CompactTrace.Digamma.digamma_strip_bound