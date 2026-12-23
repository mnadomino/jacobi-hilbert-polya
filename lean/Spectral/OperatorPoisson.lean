import Spectral.OperatorInner
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! Two endpoint masses from radial concentration, paper/quotient.tex §2.3. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace AddCircle
open scoped Topology Real ComplexConjugate

namespace HilbertPolya.Spectral.Translation.Radial

private abbrev T := AddCircle (1 : ℝ)
private def unitPt (x : T) : ℂ := x.toCircle

private theorem unit_norm (x : T) : ‖unitPt x‖ = 1 := Circle.norm_coe _

private theorem unit_cont : Continuous unitPt := continuous_toCircle.subtype_val

private theorem circle (f : ℂ → ℝ) (r : ℝ) :
    (∫ x, f (point r x) ∂dm) = Real.circleAverage f 0 r := by
  rw [dm, integral_haarAddCircle, inv_one, one_smul, ← AddCircle.intervalIntegral_preimage 1 0,
    zero_add, Real.circleAverage_def]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => f (circleMap 0 r θ)) Real.two_pi_pos.ne'
  rw [mul_zero, mul_one] at h
  simpa only [point, toCircle_apply_mk, div_one, Circle.coe_exp, circleMap, zero_add] using h

private theorem scale (r : ℝ) (hr : 0 < r) (w : ℂ) (x : T) :
    poissonKernel 0 (r*w) (point r x) = poissonKernel 0 w (unitPt x) := by
  change poissonKernel 0 (r*w) (r*unitPt x) = _
  simp only [poissonKernel_def, sub_zero, ← mul_sub, norm_mul, mul_pow, ← mul_sub]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr
    (Complex.ofReal_ne_zero.mpr hr.ne')))]

variable {u : ℂ → ℝ}

theorem radial_poisson (hu : ∀ w : ℂ, ‖w‖ < 1 → HarmonicAt u w)
    {r : ℝ} (hr : 0 < r) (h1 : r < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ x, poissonKernel 0 w (x.toCircle : ℂ) * u (point r x) ∂dm) = u (r*w) := by
  have hh : HarmonicOnNhd u (Metric.closedBall 0 r) :=
    fun z hz => hu z (lt_of_le_of_lt (by simpa using hz : ‖z‖ ≤ r) h1)
  have h : (r:ℂ)*w ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hw
  rw [← hh.circleAverage_poissonKernel_smul h, ← circle]
  exact integral_congr_ae (ae_of_all _ fun x =>
    congrArg (fun a => a * u (point r x)) (scale r hr w x).symm)

private theorem mass (hu : ∀ w : ℂ, ‖w‖ < 1 → HarmonicAt u w)
    {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    (∫ x, u (point r x) ∂dm) = u 0 := by
  simpa [poissonKernel_def] using radial_poisson hu hr h1 (w := 0) (by simp)

private theorem radial_cont (hu : ∀ w : ℂ, ‖w‖ < 1 → HarmonicAt u w)
    {r : ℝ} (hr : 0 < r) (h1 : r < 1) : Continuous (fun x => u (point r x)) := by
  have h : Continuous (point r) := continuous_const.mul unit_cont
  exact continuous_iff_continuousAt.mpr fun x =>
    (hu _ ((point_norm hr.le x).trans_lt h1)).1.continuousAt.comp (h.continuousAt)

private theorem radii : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
  ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

private theorem int_cont {f : T → ℝ} (h : Continuous f) : Integrable f dm :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def Away (u : ℂ → ℝ) : Prop :=
  ∀ A : Set T, IsCompact A → (∀ x ∈ A, unitPt x ≠ 1 ∧ unitPt x ≠ -1) →
    Tendsto (fun r : ℝ => ∫ x in A, u (point r x) ∂dm) (𝓝[<] 1) (𝓝 0)

/-- A continuous test vanishing at the ends contributes nothing in the limit. -/
private theorem test_zero (hu : ∀ w : ℂ, ‖w‖ < 1 → HarmonicAt u w)
    (hn : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ u w) (ha : Away u)
    {g : T → ℝ} (hg : Continuous g)
    (hz : ∀ x, unitPt x = 1 ∨ unitPt x = -1 → g x = 0) :
    Tendsto (fun r : ℝ => ∫ x, g x * u (point r x) ∂dm) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h0 := hn 0 (by simp)
  let δ := ε / (1 + u 0)
  have hd : 0 < δ := by unfold δ; positivity
  let A := {x | δ ≤ |g x|}
  have hc : IsCompact A := (isClosed_le continuous_const hg.abs).isCompact
  have he : ∀ x ∈ A, unitPt x ≠ 1 ∧ unitPt x ≠ -1 := by
    intro x hx
    have h : ¬ (unitPt x = 1 ∨ unitPt x = -1) := by
      intro h
      change δ ≤ |g x| at hx
      rw [hz x h, abs_zero] at hx
      exact hd.not_ge hx
    exact not_or.mp h
  have ht := (ha A hc he).const_mul M |>.const_add (δ * u 0)
  have hb : δ * u 0 + M * 0 < ε := by
    rw [mul_zero, add_zero]
    unfold δ
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [radii, ht.eventually (gt_mem_nhds hb)] with r hr hlim
  let f := fun x => u (point r x)
  have hf : Continuous f := radial_cont hu hr.1 hr.2
  have hi := (int_cont hf).const_mul δ
  have hj := ((int_cont hf).indicator hc.measurableSet).const_mul M
  have hh : ∀ x, |g x * f x| ≤ δ * f x + M * A.indicator f x := by
    intro x
    have hp := hn _ ((point_norm hr.1.le x).trans_lt hr.2)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ f x from hp)]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact le_add_of_nonneg_of_le (mul_nonneg hd.le hp) (mul_le_mul_of_nonneg_right
        (by simpa using hM x (mem_univ x)) hp)
    · rw [indicator_of_notMem hx, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hx) hp
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (abs_integral_le_integral_abs.trans
    (integral_mono (int_cont (hg.mul hf).abs) (hi.add hj) hh)) ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj, integral_const_mul, integral_const_mul, integral_indicator hc.measurableSet]
  unfold f
  rw [mass hu hr.1 hr.2]
  exact hlim


private def weight (x : T) := ((unitPt x).re + 1) / 2

private theorem weight_cont : Continuous weight :=
  ((Complex.continuous_re.comp unit_cont).add continuous_const).div_const 2

private theorem weight_bounds (x : T) : weight x ∈ Icc (0:ℝ) 1 := by
  have h := Complex.abs_re_le_norm (unitPt x)
  rw [unit_norm, abs_le] at h
  unfold weight
  constructor <;> linarith

private def plusMass (u : ℂ → ℝ) (r : ℝ) : ℝ :=
  ∫ x, weight x * u (point r x) ∂dm

private theorem plus_bounds (hu : ∀ w : ℂ, ‖w‖ < 1 → HarmonicAt u w)
    (hn : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ u w) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    plusMass u r ∈ Icc 0 (u 0) := by
  have h (x : T) := hn _ ((point_norm hr.le x).trans_lt h1)
  refine ⟨integral_nonneg (fun x => mul_nonneg (weight_bounds x).1 (h x)), ?_⟩
  have hc := radial_cont hu hr h1
  exact (integral_mono (int_cont (weight_cont.mul hc)) (int_cont hc)
    (fun x => mul_le_of_le_one_left (h x) (weight_bounds x).2)).trans_eq (mass hu hr h1)

private theorem kernel_cont {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous (fun x => poissonKernel 0 w (unitPt x)) := by
  simp only [poissonKernel_def, sub_zero]
  apply Continuous.div ((unit_cont.norm.pow 2).sub continuous_const)
    ((unit_cont.sub continuous_const).norm.pow 2)
  intro x
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (ne_of_apply_ne norm ((unit_norm x).trans_ne hw.ne'))))

private theorem affine_limit (hu : ∀ w : ℂ, ‖w‖ < 1 → HarmonicAt u w)
    (hn : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ u w) (ha : Away u) {w : ℂ} (hw : ‖w‖ < 1) :
    Tendsto (fun r => poissonKernel 0 w 1 * plusMass u r +
      poissonKernel 0 w (-1) * (u 0 - plusMass u r)) (𝓝[<] 1) (𝓝 (u w)) := by
  let C := poissonKernel 0 w 1 - poissonKernel 0 w (-1)
  let D := poissonKernel 0 w (-1)
  let k := fun x => poissonKernel 0 w (unitPt x)
  let g := fun x => k x - C * weight x - D
  have hg : Continuous g :=
    ((kernel_cont hw).sub (continuous_const.mul weight_cont)).sub continuous_const
  have hz : ∀ x, unitPt x = 1 ∨ unitPt x = -1 → g x = 0 := by
    intro x hx
    rcases hx with hx | hx <;> simp [g, k, weight, hx, C, D]
  have ht : Tendsto (fun r : ℝ => (r:ℂ)*w) (𝓝[<] 1) (𝓝 w) := by
    simpa using! ((Complex.continuous_ofReal.mul continuous_const :
      Continuous (fun r : ℝ => (r:ℂ)*w)).continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
  have hl := ((hu w hw).1.continuousAt.tendsto.comp ht).sub (test_zero hu hn ha hg hz)
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [radii] with r hr
  let f := fun x => u (point r x)
  have hc : Continuous f := radial_cont hu hr.1 hr.2
  have hk : Integrable (fun x => k x * f x) dm := int_cont ((kernel_cont hw).mul hc)
  have hi : Integrable (fun x => C * (weight x * f x)) dm :=
    (int_cont (weight_cont.mul hc)).const_mul C
  have hki : Integrable (fun x => k x * f x - C * (weight x * f x)) dm := hk.sub hi
  have hj := (int_cont hc).const_mul D
  have he (x : T) : g x * f x = k x * f x - C * (weight x * f x) - D * f x := by
    unfold g
    ring
  change u (r*w) - (∫ x, g x * f x ∂dm) = _
  simp_rw [he]
  rw [integral_sub hki hj, integral_sub hk hi,
    integral_const_mul, integral_const_mul]
  change u (r*w) - ((∫ x, poissonKernel 0 w (x.toCircle : ℂ) * u (point r x) ∂dm)
    - C * plusMass u r - D * (∫ x, u (point r x) ∂dm)) = _
  rw [radial_poisson hu hr.1 hr.2 hw, mass hu hr.1 hr.2]
  unfold C D
  ring

/-- A nonnegative harmonic function with vanishing radial mass on compact
sets away from the two ends is a sum of their Poisson kernels. -/
theorem two_ends (hu : ∀ w : ℂ, ‖w‖ < 1 → HarmonicAt u w)
    (hn : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ u w)
    (ha : ∀ A : Set (AddCircle (1:ℝ)), IsCompact A →
      (∀ x ∈ A, (x.toCircle : ℂ) ≠ 1 ∧ (x.toCircle : ℂ) ≠ -1) →
      Tendsto (fun r : ℝ => ∫ x in A, u (point r x) ∂dm) (𝓝[<] 1) (𝓝 0)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = u 0 ∧
      ∀ w : ℂ, ‖w‖ < 1 → u w = a * poissonKernel 0 w 1 + b * poissonKernel 0 w (-1) := by
  have hm : map (plusMass u) (𝓝[<] 1) ≤ 𝓟 (Icc 0 (u 0)) :=
    le_principal_iff.mpr (show ∀ᶠ r in 𝓝[<] 1, plusMass u r ∈ Icc 0 (u 0) from
      radii.mono fun _ h => plus_bounds hu hn h.1 h.2)
  obtain ⟨a,ha',hc⟩ := isCompact_Icc.exists_mapClusterPt hm
  refine ⟨a,u 0 - a,ha'.1,sub_nonneg.mpr ha'.2,by ring,?_⟩
  intro w hw
  let L := fun t => poissonKernel 0 w 1 * t + poissonKernel 0 w (-1) * (u 0 - t)
  have hL : Continuous L := by unfold L; fun_prop
  have h : Tendsto (L ∘ plusMass u) (𝓝[<] 1) (𝓝 (u w)) := affine_limit hu hn ha hw
  have he : L a = u w :=
    eq_of_nhds_neBot ((hc.continuousAt_comp hL.continuousAt).clusterPt.mono h).neBot
  rw [← he]
  unfold L
  ring

#check two_ends
#print axioms two_ends

/-- The residual logarithm of a zero-free isometric divisor of the actual
kernel has only the two endpoint terms. No outer hypothesis on the cofactor. -/
theorem inner_poisson {s f : DiskSeq} (hs : DiskInner s)
    (hf : hs.mult f = diskUnitary Theta.K) (hz : ∀ w : ℂ, ‖w‖ < 1 → diskEval s w ≠ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = -Real.log ‖diskEval s 0‖ ∧
      ∀ w : ℂ, ‖w‖ < 1 → -Real.log ‖diskEval s w‖ =
        a * poissonKernel 0 w 1 + b * poissonKernel 0 w (-1) := by
  apply two_ends (u := fun w => -Real.log ‖diskEval s w‖)
  · intro w hw
    exact ((analyticOnNhd_diskEval s w hw).harmonicAt_log_norm (hz w hw)).neg
  · intro w hw
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hs.norm_eval_le_one hw))
  · intro A hc ha
    refine (arc_log_limit hs hf hc ha).2.congr' ?_
    filter_upwards [radii] with r hr
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact abs_of_nonpos (Real.log_nonpos (norm_nonneg _)
      (hs.norm_eval_le_one ((point_norm hr.1.le x).trans_lt hr.2)))

#check inner_poisson
#print axioms inner_poisson

/-- Sharp coefficient evaluation bound with normalized circle measure. -/
theorem eval_bound (f : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖diskEval f w‖ ≤ ‖f‖ / Real.sqrt (1 - ‖w‖ ^ 2) := by
  have h := hasSum_geometric_of_lt_one (sq_nonneg ‖w‖)
    (show ‖w‖ ^ 2 < 1 by nlinarith [norm_nonneg w])
  let v : DiskSeq := ⟨fun n => conj (w^n), memℓp_gen (by
    simpa [norm_pow, ← pow_mul, Nat.mul_comm] using h.summable)⟩
  have hv (n : ℕ) : v n = conj (w ^ n) := rfl
  have hv2 : ‖v‖ ^ 2 = (1 - ‖w‖ ^ 2)⁻¹ := by
    have hs : HasSum (fun n : ℕ => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num) v
    apply hs.unique
    simpa [hv, norm_pow, ← pow_mul, Nat.mul_comm] using h
  have he : inner ℂ v f = diskEval f w := by
    apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
    simpa only [RCLike.inner_apply, hv, starRingEnd_self_apply] using diskEval_hasSum f hw
  rw [← he]
  refine (norm_inner_le_norm v f).trans_eq ?_
  have hv1 := congrArg Real.sqrt hv2
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv] at hv1
  rw [hv1, div_eq_mul_inv, mul_comm]

private theorem kernel_nn {w η : ℂ} (hw : ‖w‖ < 1) (hη : ‖η‖ = 1) :
    0 ≤ poissonKernel 0 w η := by
  rw [poissonKernel_def, sub_zero, sub_zero, hη, one_pow]
  exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw.le)) (sq_nonneg _)

private theorem upper {s f : DiskSeq} (hs : DiskInner s)
    (hf : hs.mult f = diskUnitary Theta.K) (hz : ∀ w : ℂ, ‖w‖ < 1 → diskEval s w ≠ 0)
    {w : ℂ} (hw : ‖w‖ < 1) {t : ℝ} (ht : t ≤ -Real.log ‖diskEval s w‖) :
    ‖diskEval (diskUnitary Theta.K) w‖ ≤
      ‖Theta.K‖ / Real.sqrt (1 - ‖w‖^2) * Real.exp (-t) := by
  have hn : ‖f‖ = ‖Theta.K‖ := by
    rw [← hs.mult.norm_map f, hf, diskUnitary.norm_map]
  have hl : ‖diskEval s w‖ ≤ Real.exp (-t) := by
    have hp := norm_pos_iff.mpr (hz w hw)
    exact (Real.exp_log hp).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
  rw [← hf, hs.eval_mult _ hw, norm_mul, mul_comm, ← hn]
  exact mul_le_mul (eval_bound f hw) hl (norm_nonneg _) (by positivity)

/-- A failure of the simultaneous jet criterion forces exponential suppression
at one of the two ends with a single strictly positive mass for all disk points. -/
theorem endpoint_obstruction
    (h : ¬ (∀ g : X, g ∈ I Theta.K ↔ ∀ z ∈ Arithmetic.XiZeros, ∀ j < Arithmetic.XiOrder z,
      iteratedDeriv j (fourier g) z = 0)) :
    ∃ (η : ℂ) (M : ℝ), (η = 1 ∨ η = -1) ∧ 0 < M ∧ ∀ w : ℂ, ‖w‖ < 1 →
      ‖diskEval (diskUnitary Theta.K) w‖ ≤
        ‖Theta.K‖ / Real.sqrt (1 - ‖w‖^2) * Real.exp (-(M * poissonKernel 0 w η)) := by
  obtain ⟨s,hs,f,hf,hz,he⟩ := jet_reduction
  obtain ⟨a,b,ha,hb,hab,hp⟩ := inner_poisson hs hf hz
  have hw : ‖(0:ℂ)‖ < 1 := by simp
  have h0 : ‖diskEval s 0‖ < 1 := lt_of_le_of_ne (hs.norm_eval_le_one hw) (mt he.mpr h)
  have ht : 0 < a + b :=
    hab.symm ▸ neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (hz 0 hw)) h0)
  by_cases hpos : 0 < a
  · refine ⟨1,a,Or.inl rfl,hpos,fun w hw => upper hs hf hz hw ?_⟩
    rw [hp w hw]
    exact le_add_of_nonneg_right (mul_nonneg hb (kernel_nn hw (by simp)))
  · refine ⟨-1,b,Or.inr rfl,by linarith,fun w hw => upper hs hf hz hw ?_⟩
    rw [hp w hw]
    exact le_add_of_nonneg_left (mul_nonneg ha (kernel_nn hw (by simp)))

#check eval_bound
#print axioms eval_bound
#check endpoint_obstruction
#print axioms endpoint_obstruction

#check radial_poisson
#print axioms radial_poisson

end HilbertPolya.Spectral.Translation.Radial
