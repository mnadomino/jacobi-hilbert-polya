import Spectral.OperatorWandering
import Spectral.XiStrip
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The analytic disk function and its boundary arcs, paper/quotient.tex §2.3. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate Real

namespace HilbertPolya.Spectral.Translation

def cayley (w : ℂ) := (1+w)/(1-w)

def stripInv (w : ℂ) := Complex.log (cayley w) / (↑(π/2 : ℝ) : ℂ)

private theorem cayley_re (w : ℂ) :
    (cayley w).re = (1 - ‖w‖^2) / Complex.normSq (1-w) := by
  rw [cayley, Complex.div_re, ← add_div, ← Complex.normSq_eq_norm_sq w]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, Complex.one_re, Complex.normSq_apply]
  ring

private theorem cayley_ne {w : ℂ} (hp : w ≠ 1) (hm : w ≠ -1) : cayley w ≠ 0 :=
  div_ne_zero (by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left hm) (sub_ne_zero.mpr hp.symm)

private theorem inside {w : ℂ} (hw : ‖w‖ < 1) : w ≠ 1 ∧ w ≠ -1 := by
  constructor <;> intro h <;> simp [h] at hw

theorem stripInv_mem {w : ℂ} (hw : ‖w‖ < 1) : |(stripInv w).im| < 1 := by
  have hp := (inside hw).1
  have h : 0 < (cayley w).re := by
    rw [cayley_re]
    exact div_pos (by nlinarith [norm_nonneg w])
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr hp.symm))
  rw [stripInv, Complex.div_ofReal_im, Complex.log_im, abs_div, abs_of_pos
    (by positivity : 0 < π/2), div_lt_one (by positivity)]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl h)

theorem stripInv_edge {w : ℂ} (hw : ‖w‖ = 1) (hp : w ≠ 1) (hm : w ≠ -1) :
    |(stripInv w).im| = 1 ∧ cayley w ∈ Complex.slitPlane := by
  have hr : (cayley w).re = 0 := by simp [cayley_re, hw]
  have hn := cayley_ne hp hm
  have ha : |(cayley w).arg| = π/2 := by
    apply le_antisymm (Complex.abs_arg_le_pi_div_two_iff.mpr hr.ge)
    exact le_of_not_gt fun h => (Complex.abs_arg_lt_pi_div_two_iff.mp h).elim
      (not_lt.mpr hr.le) hn
  constructor
  · rw [stripInv, Complex.div_ofReal_im, Complex.log_im, abs_div, ha,
      abs_of_pos (by positivity : 0 < π/2), div_self (by positivity)]
  · exact Complex.mem_slitPlane_iff.mpr (.inr fun hi => hn (Complex.ext hr hi))

private theorem exp_double {w : ℂ} (hp : w ≠ 1) (hm : w ≠ -1) :
    Complex.exp (stripD * stripInv w + stripD * stripInv w) = cayley w := by
  have hn := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [show (stripD : ℂ) * stripInv w + stripD * stripInv w = Complex.log (cayley w) by
    unfold stripD stripInv
    push_cast
    field_simp
    ring, Complex.exp_log (cayley_ne hp hm)]

private theorem cosh_identity {w : ℂ} (hp : w ≠ 1) (hm : w ≠ -1) :
    Complex.cosh (stripD * stripInv w) * Complex.exp (stripD * stripInv w) = 1 / (1-w) := by
  rw [Complex.cosh, div_mul_eq_mul_div, add_mul, ← Complex.exp_add, exp_double hp hm,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, cayley]
  have h := sub_ne_zero.mpr hp.symm
  field_simp
  ring

theorem stripB_stripInv {w : ℂ} (hw : ‖w‖ < 1) : stripB (stripInv w) = w := by
  obtain ⟨hp,hm⟩ := inside hw
  rw [stripB, Complex.tanh_eq_sinh_div_cosh,
    div_eq_iff (strip_cosh_ne_zero _ (stripInv_mem hw))]
  apply mul_right_cancel₀ (Complex.exp_ne_zero ((stripD : ℂ) * stripInv w))
  rw [mul_assoc w, cosh_identity hp hm, Complex.sinh, div_mul_eq_mul_div, sub_mul,
    ← Complex.exp_add, exp_double hp hm, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, cayley]
  have h := sub_ne_zero.mpr hp.symm
  field_simp
  ring

/-- Explicit continuation of the actual coefficient function off the two exceptional ends. -/
def kernelExtension (w : ℂ) :=
  Arithmetic.Xi (stripInv w) * Complex.cosh (stripD * stripInv w) / (Real.sqrt stripD : ℂ)

theorem kernelExtension_eq {w : ℂ} (hw : ‖w‖ < 1) :
    kernelExtension w = diskEval (diskUnitary Theta.K) w := by
  have he := diskUnitary_K _ (stripInv_mem hw)
  rw [stripB_stripInv hw, stripP, div_div_eq_mul_div] at he
  exact he.symm

theorem kernelExtension_edge {w : ℂ} (hw : ‖w‖ = 1) (hp : w ≠ 1) (hm : w ≠ -1) :
    AnalyticAt ℂ kernelExtension w ∧ kernelExtension w ≠ 0 := by
  obtain ⟨hy,hs⟩ := stripInv_edge hw hp hm
  have hn := sub_ne_zero.mpr hp.symm
  have hc : AnalyticAt ℂ cayley w :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hn
  have hi : AnalyticAt ℂ stripInv w := (hc.clog hs).div analyticAt_const
    (Complex.ofReal_ne_zero.mpr (by positivity))
  have hd : AnalyticAt ℂ (fun x => (stripD : ℂ) * stripInv x) w := analyticAt_const.mul hi
  constructor
  · exact (((Arithmetic.analyticAt_Xi _).comp hi).mul
      ((hd.cexp.add hd.neg.cexp).div analyticAt_const (by norm_num))).div
        analyticAt_const (Complex.ofReal_ne_zero.mpr (by unfold stripD; positivity))
  · have hx : Arithmetic.Xi (stripInv w) ≠ 0 := by
      intro h
      have hb := Arithmetic.Xi_strip (stripInv w) h
      linarith
    have hcos : Complex.cosh (stripD * stripInv w) ≠ 0 := by
      intro h
      have he := cosh_identity hp hm
      rw [h, zero_mul] at he
      exact (one_div_ne_zero hn) he.symm
    exact div_ne_zero (mul_ne_zero hx hcos)
      (Complex.ofReal_ne_zero.mpr (by unfold stripD; positivity))

/-- A common lower bound for F on all sufficiently large radii over a compact arc. -/
theorem kernel_arc_lower {A : Set ℂ} (hc : IsCompact A)
    (ha : ∀ w ∈ A, ‖w‖ = 1 ∧ w ≠ 1 ∧ w ≠ -1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ w ∈ A,
      c ≤ ‖diskEval (diskUnitary Theta.K) (r*w)‖ := by
  have h : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,1), ∀ w ∈ A, p.1 < ‖kernelExtension (p.2*w)‖ := by
    apply hc.eventually_forall_of_forall_eventually
    intro w hw
    obtain ⟨h1,hp,hm⟩ := ha w hw
    obtain ⟨hF,hn⟩ := kernelExtension_edge h1 hp hm
    have ht : Tendsto (fun q : (ℝ × ℝ) × ℂ => (q.1.2 : ℂ) * q.2)
        (𝓝 ((0,1),w)) (𝓝 w) := by
      simpa using (show Continuous (fun q : (ℝ × ℝ) × ℂ => (q.1.2 : ℂ) * q.2) by
        fun_prop).tendsto ((0,1),w)
    exact Tendsto.eventually_lt
      (continuous_fst.fst.tendsto _) (hF.continuousAt.norm.tendsto.comp ht)
      (norm_pos_iff.mpr hn)
  rw [nhds_prod_eq] at h
  have ht := h.curry
  obtain ⟨c,hc',h0⟩ := ((ht.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  refine ⟨c,?_,?_⟩
  · exact h0
  · filter_upwards [hc'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr1 hr0
    intro w hw
    have hw' : ‖(r : ℂ)*w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, (ha w hw).1, mul_one]
      exact hr1
    rw [← kernelExtension_eq hw']
    exact (hr w hw).le

namespace Radial

open AddCircle

abbrev dm : Measure (AddCircle (1 : ℝ)) := haarAddCircle

def point (r : ℝ) (x : AddCircle (1 : ℝ)) : ℂ := r * (toCircle x : ℂ)

theorem point_norm {r : ℝ} (hr : 0 ≤ r) (x : AddCircle (1 : ℝ)) : ‖point r x‖ = r := by
  rw [point, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]

private def coeff (a : DiskSeq) (r : ℝ) (n : ℕ) := a n * (r : ℂ)^n

private theorem coeff_le (a : DiskSeq) {r : ℝ} (h : r ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ‖coeff a r n‖ ≤ ‖a n‖ := by
  rw [coeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h.1 h.2)

private theorem sq_sum (a : DiskSeq) : HasSum (fun n => ‖a n‖^2) (‖a‖^2) := by
  simpa using lp.hasSum_norm (by norm_num) a

private def damp (a : DiskSeq) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : DiskSeq := by
  refine ⟨coeff a r, memℓp_gen ?_⟩
  norm_num
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (coeff_le a hr n) _) (sq_sum a).summable

private theorem mono_eval (n : ℕ) (x : AddCircle (1 : ℝ)) :
    _root_.fourier (n : ℤ) x = (toCircle x : ℂ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, fourier_one, pow_succ]

private def term (a : DiskSeq) (r : ℝ) (n : ℕ) : C(AddCircle (1 : ℝ), ℂ) :=
  coeff a r n • _root_.fourier (n : ℤ)

private theorem term_sum (a : DiskSeq) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    Summable (term a r) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr h1).mul_left ‖a‖) ?_
  intro n
  rw [term, norm_smul, fourier_norm, mul_one, coeff, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) a n) (by positivity)

theorem parseval (a : DiskSeq) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    (∫ x, ‖diskEval a (point r x)‖^2 ∂dm) = ∑' n : ℕ, ‖a n * (r : ℂ)^n‖^2 := by
  let f := ∑' n, term a r n
  have he (x : AddCircle (1 : ℝ)) : f x = diskEval a (point r x) := by
    unfold f
    rw [← ContinuousMap.tsum_apply (term_sum a hr h1), diskEval]
    refine tsum_congr fun n => ?_
    simp only [term, ContinuousMap.smul_apply, smul_eq_mul, mono_eval, coeff, point, mul_pow,
      mul_assoc]
  let b := damp a r ⟨hr,h1.le⟩
  have ho := (orthonormal_fourier (T := 1)).comp (fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have hl : ContinuousMap.toLp 2 dm ℂ f = ho.orthogonalFamily.linearIsometry b := by
    exact ((ContinuousMap.toLp 2 dm ℂ).hasSum (term_sum a hr h1).hasSum).unique
      (by
        simp only [term, map_smul]
        exact ho.orthogonalFamily.hasSum_linearIsometry b)
  have hi := ContinuousMap.inner_toLp dm f f
  rw [hl, LinearIsometry.inner_map_map, inner_self_eq_norm_sq_to_K] at hi
  rw [← show ‖b‖^2 = ∑' n : ℕ, ‖a n * (r : ℂ)^n‖^2 from (sq_sum b).tsum_eq.symm]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow]
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, he, Complex.ofReal_pow] at hi ⊢
  exact hi.symm

theorem mean_limit (a : DiskSeq) :
    Tendsto (fun r : ℝ => ∫ x, ‖diskEval a (point r x)‖^2 ∂dm)
      (𝓝[<] 1) (𝓝 (‖a‖^2)) := by
  have hc : ContinuousOn (fun r => ∑' n : ℕ, ‖coeff a r n‖^2) (Icc (0:ℝ) 1) := by
    refine continuousOn_tsum (f := fun n r => ‖coeff a r n‖^2)
      (fun i => by unfold coeff; fun_prop) (sq_sum a).summable ?_
    intro n r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (coeff_le a hr n) _
  have hmem : Icc (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r h1 h0
    exact ⟨h0.le,le_of_lt h1⟩
  have ht := (hc 1 (right_mem_Icc.mpr zero_le_one)).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
  have he : (∑' n : ℕ, ‖coeff a 1 n‖^2) = ‖a‖^2 := by simpa [coeff] using (sq_sum a).tsum_eq
  dsimp only at ht
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [hmem,self_mem_nhdsWithin] with r hr h1
  exact (parseval a hr.1 h1).symm


private theorem log_control {s y c δ : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hy : 0 ≤ y) (hc : 0 < c) (hd : 0 < δ) (hl : c ≤ s*y) :
    c * |Real.log s| ≤ (1-s^2)/δ + δ*y^2 := by
  have hp : 0 < s := lt_of_le_of_ne hs (by rintro h; rw [← h, zero_mul] at hl; linarith)
  have hb : s * |Real.log s| ≤ 1-s := by
    rw [abs_of_nonpos (Real.log_nonpos hs hs'), ← Real.log_inv]
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hs
    rwa [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at h
  calc
    _ ≤ s*y * |Real.log s| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    _ = (s * |Real.log s|) * y := by ring
    _ ≤ (1-s)*y := mul_le_mul_of_nonneg_right hb hy
    _ ≤ _ := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hd]
      nlinarith [sq_nonneg (δ*y-(1-s)), mul_nonneg hs (sub_nonneg.mpr hs'),
        sq_nonneg (δ*y)]

private theorem cont (a : DiskSeq) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    Continuous (fun x => diskEval a (point r x)) := by
  have h : Continuous (point r) := continuous_const.mul continuous_toCircle.subtype_val
  exact (analyticOnNhd_diskEval a).continuousOn.comp_continuous h
    (fun x => (point_norm hr x).trans_lt h1)

private theorem arc_lower {A : Set (AddCircle (1:ℝ))} (hc : IsCompact A)
    (ha : ∀ x ∈ A, (toCircle x : ℂ) ≠ 1 ∧ (toCircle x : ℂ) ≠ -1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ x ∈ A,
      c ≤ ‖diskEval (diskUnitary Theta.K) (point r x)‖ := by
  obtain ⟨c,hc',hr⟩ := kernel_arc_lower (hc.image continuous_toCircle.subtype_val)
    (by rintro _ ⟨x,hx,rfl⟩; exact ⟨Circle.norm_coe _,ha x hx⟩)
  exact ⟨c,hc',hr.mono fun _ h x hx => h _ ⟨x,hx,rfl⟩⟩


private theorem arc_bound {e a : DiskSeq} (he : DiskInner e)
    (hf : he.mult a = diskUnitary Theta.K) {A : Set (AddCircle (1:ℝ))} (hc : IsCompact A)
    {r c δ : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (hc' : 0 < c) (hd : 0 < δ)
    (hl : ∀ x ∈ A, c ≤ ‖diskEval (diskUnitary Theta.K) (point r x)‖) :
    IntegrableOn (fun x => |Real.log ‖diskEval e (point r x)‖|) A dm ∧
    c * (∫ x in A, |Real.log ‖diskEval e (point r x)‖| ∂dm) ≤
      (1 - ∫ x, ‖diskEval e (point r x)‖^2 ∂dm) / δ +
        δ * ∫ x, ‖diskEval a (point r x)‖^2 ∂dm := by
  have hw (x) : ‖point r x‖ < 1 := (point_norm hr x).trans_lt h1
  have hp (x) (hx : x ∈ A) : c ≤ ‖diskEval e (point r x)‖ * ‖diskEval a (point r x)‖ := by
    simpa only [← hf, he.eval_mult a (hw x), norm_mul] using hl x hx
  have hs (x) := he.norm_eval_le_one (hw x)
  have hi : IntegrableOn (fun x => |Real.log ‖diskEval e (point r x)‖|) A dm := by
    apply ContinuousOn.integrableOn_compact hc
    refine ((cont e hr h1).norm.continuousOn.log ?_).abs
    intro x hx h
    have ht := hp x hx
    rw [h,zero_mul] at ht
    exact hc'.not_ge ht
  refine ⟨hi,?_⟩
  let f := fun x => (1 - ‖diskEval e (point r x)‖^2) / δ
  let g := fun x => δ * ‖diskEval a (point r x)‖^2
  have fi : Integrable f dm :=
    ((continuous_const.sub ((cont e hr h1).norm.pow 2)).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have gi : Integrable g dm :=
    (continuous_const.mul ((cont a hr h1).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have en : Integrable (fun x => ‖diskEval e (point r x)‖^2) dm :=
    ((cont e hr h1).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have nn : 0 ≤ᵐ[dm] fun x => f x + g x := by
    refine ae_of_all _ fun x => add_nonneg (div_nonneg (sub_nonneg.mpr
      (pow_le_one₀ (norm_nonneg _) (hs x))) hd.le) (mul_nonneg hd.le (sq_nonneg _))
  rw [← integral_const_mul]
  refine (setIntegral_mono_on (hi.const_mul c) (fi.add gi).integrableOn hc.measurableSet
    (fun x hx => log_control (norm_nonneg _) (hs x) (norm_nonneg _) hc' hd (hp x hx))).trans ?_
  refine (setIntegral_le_integral (fi.add gi) nn).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add fi gi]
  unfold f g
  rw [integral_div, integral_sub (integrable_const _) en, integral_const_mul]
  simp

/-- No radial logarithmic mass remains on any compact arc away from the two ends. -/
theorem arc_log_limit {e a : DiskSeq} (he : DiskInner e)
    (hf : he.mult a = diskUnitary Theta.K) {A : Set (AddCircle (1:ℝ))} (hc : IsCompact A)
    (ha : ∀ x ∈ A, (toCircle x : ℂ) ≠ 1 ∧ (toCircle x : ℂ) ≠ -1) :
    (∀ᶠ r : ℝ in 𝓝[<] 1, IntegrableOn (fun x => |Real.log ‖diskEval e (point r x)‖|) A dm) ∧
    Tendsto (fun r : ℝ => ∫ x in A, |Real.log ‖diskEval e (point r x)‖| ∂dm)
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨c,hc',hl⟩ := arc_lower hc ha
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
    ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  constructor
  · filter_upwards [hr,hl] with r h h'
    exact (arc_bound he hf hc h.1.le h.2 hc' zero_lt_one h').1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := c*ε/(1+‖a‖^2)
  have hd : 0 < δ := by unfold δ; positivity
  have he1 : ‖e‖ = 1 := he.1 0
  have ht := ((tendsto_const_nhds (x := (1:ℝ)) |>.sub (mean_limit e)).div_const δ).add
    ((mean_limit a).const_mul δ)
  have hb : (1 - ‖e‖^2)/δ + δ*‖a‖^2 < c*ε := by
    rw [he1,one_pow,sub_self,zero_div,zero_add]
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hr,hl,ht.eventually (gt_mem_nhds hb)] with r h h' hu
  have hn : 0 ≤ ∫ x in A, |Real.log ‖diskEval e (point r x)‖| ∂dm :=
    integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact lt_of_mul_lt_mul_left
    (lt_of_le_of_lt (arc_bound he hf hc h.1.le h.2 hc' hd h').2 hu) hc'.le


end Radial


theorem strip_regular {z : ℂ} (hz : |z.im| < 1) :
    AnalyticAt ℂ stripP z ∧ AnalyticAt ℂ stripB z ∧ deriv stripB z ≠ 0 := by
  let t := (stripD : ℂ) * z
  have h := strip_cosh_ne_zero z hz
  have hd : AnalyticAt ℂ (fun x => (stripD : ℂ) * x) z := analyticAt_const.mul analyticAt_id
  have hc : AnalyticAt ℂ (fun x => Complex.cosh (stripD * x)) z :=
    (hd.cexp.add hd.neg.cexp).div analyticAt_const (by norm_num)
  have hs : AnalyticAt ℂ (fun x => Complex.sinh (stripD * x)) z :=
    (hd.cexp.sub hd.neg.cexp).div analyticAt_const (by norm_num)
  refine ⟨analyticAt_const.div hc h,hs.div hc h,?_⟩
  have hd' : HasDerivAt (fun x : ℂ => (stripD : ℂ)*x) (stripD : ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (stripD : ℂ)
  have hs' : HasDerivAt (fun x : ℂ => Complex.sinh (stripD*x))
      (Complex.cosh t * stripD) z := by
    convert (hd'.cexp.sub hd'.neg.cexp).div_const 2 using 1
    · rfl
    · simp only [Complex.cosh, t, Pi.neg_apply]
      ring
  have hc' : HasDerivAt (fun x : ℂ => Complex.cosh (stripD*x))
      (Complex.sinh t * stripD) z := by
    convert (hd'.cexp.add hd'.neg.cexp).div_const 2 using 1
    · rfl
    · simp only [Complex.sinh, t, Pi.neg_apply]
      ring
  have he : HasDerivAt stripB ((stripD : ℂ) / Complex.cosh t ^ 2) z := by
    convert hs'.div hc' h using 1
    · rfl
    · change _ = (Complex.cosh t * ↑stripD * Complex.cosh t -
        Complex.sinh t * (Complex.sinh t * ↑stripD)) / Complex.cosh t ^ 2
      rw [show Complex.cosh t * ↑stripD * Complex.cosh t -
        Complex.sinh t * (Complex.sinh t * ↑stripD) =
        (Complex.cosh t ^ 2 - Complex.sinh t ^ 2) * ↑stripD by ring,
        Complex.cosh_sq_sub_sinh_sq, one_mul]
  rw [he.deriv]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by unfold stripD; positivity)) (pow_ne_zero _ h)

theorem fourier_order (g : X) {z : ℂ} (hz : |z.im| < 1) :
    analyticOrderAt (fourier g) z =
      analyticOrderAt (diskEval (diskUnitary g)) (stripB z) := by
  obtain ⟨hp,hb,hd⟩ := strip_regular hz
  have he : fourier g =ᶠ[𝓝 z] stripP * (diskEval (diskUnitary g) ∘ stripB) := by
    filter_upwards [(isOpen_lt Complex.continuous_im.abs continuous_const).eventually_mem hz]
      with w hw
    exact fourier_diskUnitary g w hw
  have hf := analyticOnNhd_diskEval (diskUnitary g) (stripB z) (norm_stripB_lt_one _ hz)
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hp (hf.comp hb),
    hp.analyticOrderAt_eq_zero.mpr (stripP_ne_zero z hz), zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hb hd]

theorem inner_order {e a : DiskSeq} (he : DiskInner e)
    (hf : he.mult a = diskUnitary Theta.K) (ha : shiftSpan a = ⊤)
    {z : ℂ} (hz : |z.im| < 1) :
    analyticOrderAt (diskEval e) (stripB z) = analyticOrderAt Arithmetic.Xi z := by
  have hw := norm_stripB_lt_one z hz
  have h : diskEval (diskUnitary Theta.K) =ᶠ[𝓝 (stripB z)] diskEval e * diskEval a := by
    rw [← hf]
    filter_upwards [(isOpen_lt continuous_norm continuous_const).eventually_mem hw] with w hw'
    exact he.eval_mult a hw'
  have ha' := analyticOnNhd_diskEval a (stripB z) hw
  rw [← fourier_K, fourier_order _ hz, analyticOrderAt_congr h,
    analyticOrderAt_mul (analyticOnNhd_diskEval e _ hw) ha',
    ha'.analyticOrderAt_eq_zero.mpr (diskEval_ne_zero_of_cyclic ha hw), add_zero]


theorem inner_order_disk {e a : DiskSeq} (he : DiskInner e)
    (hf : he.mult a = diskUnitary Theta.K) (ha : shiftSpan a = ⊤)
    {w : ℂ} (hw : ‖w‖ < 1) :
    analyticOrderAt (diskEval e) w = analyticOrderAt Arithmetic.Xi (stripInv w) := by
  simpa only [stripB_stripInv hw] using inner_order he hf ha (stripInv_mem hw)

theorem orbit_order_le {g : X} (hg : g ∈ I Theta.K) {z : ℂ} (hz : |z.im| < 1) :
    analyticOrderAt Arithmetic.Xi z ≤ analyticOrderAt (fourier g) z := by
  obtain ⟨e,he,a,hf,ha,hr,_⟩ := inner_outer_K
  have hm : diskUnitary g ∈ LinearMap.range he.mult.toLinearMap := by
    rw [hr]
    change diskUnitary.symm (diskUnitary g) ∈ I Theta.K
    rwa [diskUnitary.symm_apply_apply]
  obtain ⟨b,hb⟩ := hm
  change he.mult b = diskUnitary g at hb
  have hw := norm_stripB_lt_one z hz
  have h : diskEval (diskUnitary g) =ᶠ[𝓝 (stripB z)] diskEval e * diskEval b := by
    rw [← hb]
    filter_upwards [(isOpen_lt continuous_norm continuous_const).eventually_mem hw] with w hw'
    exact he.eval_mult b hw'
  rw [fourier_order _ hz, analyticOrderAt_congr h,
    analyticOrderAt_mul (analyticOnNhd_diskEval e _ hw) (analyticOnNhd_diskEval b _ hw),
    inner_order he hf ha hz]
  exact le_self_add

theorem orbit_jet_zero {g : X} (hg : g ∈ I Theta.K)
    {z : ℂ} (hz : z ∈ Arithmetic.XiZeros) :
    ∀ j < Arithmetic.XiOrder z, iteratedDeriv j (fourier g) z = 0 := by
  have h : |z.im| < 1 := (Arithmetic.Xi_strip z hz).trans_lt (by norm_num)
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticOnNhd_fourier g z h),
    Arithmetic.XiOrder, Nat.cast_analyticOrderNatAt (Arithmetic.Xi_order_finite z)]
  exact orbit_order_le hg h

/-- Simultaneous order and open-arc conclusions for the actual orbit inner factor. -/
theorem kernel_inner_arcs :
    ∃ (e : DiskSeq) (he : DiskInner e),
      LinearMap.range he.mult.toLinearMap = diskOrbit Theta.K ∧
      (∀ w : ℂ, ‖w‖ < 1 →
        analyticOrderAt (diskEval e) w = analyticOrderAt Arithmetic.Xi (stripInv w)) ∧
      ∀ A : Set (AddCircle (1:ℝ)), IsCompact A →
        (∀ x ∈ A, (x.toCircle : ℂ) ≠ 1 ∧ (x.toCircle : ℂ) ≠ -1) →
        Tendsto (fun r : ℝ => ∫ x in A, |Real.log ‖diskEval e (Radial.point r x)‖| ∂Radial.dm)
          (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨e,he,a,hf,ha,hr,_⟩ := inner_outer_K
  exact ⟨e,he,hr,fun _ hw => inner_order_disk he hf ha hw,
    fun _ hc h => (Radial.arc_log_limit he hf hc h).2⟩

private def zeroJet (z : Arithmetic.XiZeros) (j : ℕ) : DiskSeq →L[ℂ] ℂ :=
  (jet j z.val ((Arithmetic.Xi_strip _ z.property).trans_lt (by norm_num))).comp
    diskUnitary.symm.toLinearIsometry.toContinuousLinearMap

/-- Disk image of the full simultaneous jet conditions of Lemma 2.1. -/
def jetSpace : Submodule ℂ DiskSeq :=
  ⨅ (z : Arithmetic.XiZeros) (j : Fin (Arithmetic.XiOrder z.val)), (zeroJet z j.val).ker

theorem jetSpace_closed : IsClosed (jetSpace : Set DiskSeq) := by
  simp only [jetSpace, Submodule.coe_iInf]
  exact isClosed_iInter fun z => isClosed_iInter fun j => (zeroJet z j.val).isClosed_ker

theorem mem_jetSpace (b : DiskSeq) : b ∈ jetSpace ↔
    ∀ z ∈ Arithmetic.XiZeros, ∀ j < Arithmetic.XiOrder z,
      iteratedDeriv j (fourier (diskUnitary.symm b)) z = 0 := by
  have hk (z : Arithmetic.XiZeros) (j : ℕ) : b ∈ (zeroJet z j).ker ↔
      iteratedDeriv j (fourier (diskUnitary.symm b)) z.val = 0 := by
    rw [← jet_eq_iteratedDeriv j z.val
      ((Arithmetic.Xi_strip _ z.property).trans_lt (by norm_num))]
    rfl
  simp only [jetSpace, Submodule.mem_iInf, hk]
  exact ⟨fun h z hz j hj => h ⟨z,hz⟩ ⟨j,hj⟩, fun h z j => h z z.property j j.isLt⟩

theorem jetSpace_iff_order (b : DiskSeq) : b ∈ jetSpace ↔
    ∀ z : ℂ, |z.im| < 1 →
      analyticOrderAt Arithmetic.Xi z ≤ analyticOrderAt (diskEval b) (stripB z) := by
  rw [mem_jetSpace]
  have hh (z : ℂ) (hz : |z.im| < 1) :
      analyticOrderAt Arithmetic.Xi z ≤ analyticOrderAt (diskEval b) (stripB z) ↔
      ∀ j < Arithmetic.XiOrder z, iteratedDeriv j (fourier (diskUnitary.symm b)) z = 0 := by
    have ho := fourier_order (diskUnitary.symm b) hz
    rw [diskUnitary.apply_symm_apply] at ho
    rw [← ho, ← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (analyticOnNhd_fourier _ z hz), Arithmetic.XiOrder,
      Nat.cast_analyticOrderNatAt (Arithmetic.Xi_order_finite z)]
  constructor
  · intro h z hz
    by_cases hx : Arithmetic.Xi z = 0
    · exact (hh z hz).mpr (h z hx)
    · rw [(Arithmetic.analyticAt_Xi z).analyticOrderAt_eq_zero.mpr hx]
      exact zero_le
  · intro h z hz
    have hi := (Arithmetic.Xi_strip z hz).trans_lt (show (1:ℝ)/2 < 1 by norm_num)
    exact (hh z hi).mp (h z hi)

theorem jetSpace_invariant (b : DiskSeq) (hb : b ∈ jetSpace) : diskShift b ∈ jetSpace := by
  rw [jetSpace_iff_order] at hb ⊢
  intro z hz
  have hw := norm_stripB_lt_one z hz
  have h : diskEval (diskShift b) =ᶠ[𝓝 (stripB z)] id * diskEval b := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).eventually_mem hw] with w hw'
    exact diskEval_shift b hw'
  rw [analyticOrderAt_congr h, analyticOrderAt_mul analyticAt_id (analyticOnNhd_diskEval b _ hw)]
  exact (hb z hz).trans le_add_self

theorem orbit_le_jetSpace : diskOrbit Theta.K ≤ jetSpace := by
  intro b hb
  exact (mem_jetSpace b).mpr fun _ hz => orbit_jet_zero hb hz


/-- Compare the two wandering vectors. Their quotient is inner, has no
disk zeros and divides the actual kernel. Its cyclicity is equivalent to
the converse jet inclusion. -/
theorem residual_inner :
    ∃ (s : DiskSeq) (hs : DiskInner s) (b : DiskSeq), hs.mult b = diskUnitary Theta.K ∧
      (∀ w : ℂ, ‖w‖ < 1 → diskEval s w ≠ 0) ∧
      (diskOrbit Theta.K = jetSpace ↔ shiftSpan s = ⊤) := by
  obtain ⟨e,he,a,hf,ha,hr,_⟩ := inner_outer_K
  have hn : jetSpace ≠ ⊥ := by
    intro h
    exact diskOrbit_ne_bot Theta.K_ne_zero (bot_unique (orbit_le_jetSpace.trans h.le))
  obtain ⟨f,hfm,hi,hspan⟩ := beurling _ jetSpace_closed jetSpace_invariant hn
  have hfr := hi.range_mult.trans hspan
  have heo : e ∈ diskOrbit Theta.K := by
    rw [← hr, he.range_mult]
    exact powersOfShift_mem e 0
  obtain ⟨s,hs⟩ := (show e ∈ LinearMap.range hi.mult.toLinearMap by
    rw [hfr]
    exact orbit_le_jetSpace heo)
  change hi.mult s = e at hs
  have hp (n : ℕ) : hi.mult (powersOfShift s n) = powersOfShift e n := by
    induction n with
    | zero => exact hs
    | succ n ih => rw [powersOfShift_succ, powersOfShift_succ, hi.mult_shift, ih]
  have hsi : DiskInner s := by
    rw [DiskInner, orthonormal_iff_ite]
    intro i j
    rw [← hi.mult.inner_map_map, hp, hp]
    exact (orthonormal_iff_ite.mp he) i j
  refine ⟨s,hsi,hi.mult a,?_,?_,?_⟩
  · rw [← hf]
    apply diskEval_ext
    intro z hz
    have hw := norm_stripB_lt_one z hz
    rw [hsi.eval_mult _ hw, hi.eval_mult _ hw, he.eval_mult _ hw, ← hs, hi.eval_mult _ hw]
    ring
  · intro w hw
    have h := (jetSpace_iff_order f).mp hfm _ (stripInv_mem hw)
    rw [stripB_stripInv hw] at h
    have ho := inner_order_disk he hf ha hw
    have hg : diskEval e =ᶠ[𝓝 w] diskEval f * diskEval s := by
      rw [← hs]
      filter_upwards [(isOpen_lt continuous_norm continuous_const).eventually_mem hw] with t ht
      exact hi.eval_mult s ht
    have hsa := analyticOnNhd_diskEval s w hw
    rw [analyticOrderAt_congr hg, analyticOrderAt_mul (analyticOnNhd_diskEval f w hw) hsa] at ho
    apply hsa.analyticOrderAt_eq_zero.mp
    apply le_antisymm _ zero_le
    apply (ENat.add_le_add_iff_left (Arithmetic.Xi_order_finite (stripInv w))).mp
    rw [add_zero]
    exact (add_le_add h le_rfl).trans ho.le
  · constructor
    · intro h
      apply hi.cyclic_factor
      rw [hs, ← he.range_mult, hr, h, hspan]
    · intro ht
      refine le_antisymm orbit_le_jetSpace ?_
      have h : shiftSpan s ≤ (diskOrbit Theta.K).comap hi.mult.toLinearMap := by
        refine shiftSpan_le ((diskOrbit_closed _).preimage hi.mult.continuous) ?_ ?_
        · intro x hx
          change hi.mult (diskShift x) ∈ diskOrbit Theta.K
          rw [hi.mult_shift]
          exact diskShift_mem_orbit hx
        · change hi.mult s ∈ diskOrbit Theta.K
          rwa [hs]
      rw [ht] at h
      rw [← hfr]
      rintro _ ⟨x,rfl⟩
      exact h (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ DiskSeq))


theorem DiskInner.cyclic_iff_origin {s : DiskSeq} (hs : DiskInner s) :
    shiftSpan s = ⊤ ↔ ‖diskEval s 0‖ = 1 := by
  have hw : ‖(0:ℂ)‖ < 1 := by simp
  constructor
  · intro ht
    refine le_antisymm (hs.norm_eval_le_one hw) ?_
    have hp := norm_pos_iff.mpr (diskEvalCLM_ne_zero hw)
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    obtain ⟨x,hx⟩ := (show a ∈ LinearMap.range hs.mult.toLinearMap by
      rw [hs.range_mult, ht]; exact Submodule.mem_top)
    change hs.mult x = a at hx
    rw [← hx, diskEvalCLM_apply, hs.eval_mult _ hw, norm_mul, hs.mult.norm_map, mul_assoc]
    have hh := (diskEvalCLM 0 hw).le_opNorm x
    rw [diskEvalCLM_apply] at hh
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  · intro ht
    have h0 : diskEval s 0 = s 0 := by
      rw [diskEval, tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]),
        pow_zero, mul_one]
    have hcoeff (n : ℕ) (hn : n ≠ 0) : s n = 0 := by
      have h := (Radial.sq_sum s).summable.sum_le_tsum ({n,0} : Finset ℕ)
        (fun _ _ => sq_nonneg _)
      have hs1 : ‖s‖ = 1 := hs.1 0
      rw [(Radial.sq_sum s).tsum_eq, Finset.sum_insert (by simpa using hn),
        Finset.sum_singleton, ← h0, ht, hs1] at h
      exact norm_eq_zero.mp (by nlinarith)
    have hc (w : ℂ) : diskEval s w = diskEval s 0 := by
      rw [h0, diskEval, tsum_eq_single 0 (fun n hn => by rw [hcoeff n hn, zero_mul]),
        pow_zero, mul_one]
    have hn : diskEval s 0 ≠ 0 := norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero)
    rw [← hs.range_mult]
    apply top_unique
    intro a _
    refine ⟨(diskEval s 0)⁻¹ • a, ?_⟩
    change hs.mult _ = a
    apply diskEval_ext
    intro z hz
    have hb := norm_stripB_lt_one z hz
    rw [hs.eval_mult _ hb, hc (stripB z), ← diskEvalCLM_apply _ hb, map_smul, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn, one_mul, diskEvalCLM_apply]

/-- Scalar reduction of the actual jet characterization. The divisor
here also satisfies Radial.arc_log_limit, even without cyclicity. -/
theorem jet_reduction :
    ∃ (s : DiskSeq) (hs : DiskInner s) (b : DiskSeq), hs.mult b = diskUnitary Theta.K ∧
      (∀ w : ℂ, ‖w‖ < 1 → diskEval s w ≠ 0) ∧
      ((∀ g : X, g ∈ I Theta.K ↔ ∀ z ∈ Arithmetic.XiZeros, ∀ j < Arithmetic.XiOrder z,
          iteratedDeriv j (fourier g) z = 0) ↔ ‖diskEval s 0‖ = 1) := by
  obtain ⟨s,hs,b,hb,hn,he⟩ := residual_inner
  refine ⟨s,hs,b,hb,hn,?_⟩
  rw [← hs.cyclic_iff_origin, ← he]
  constructor
  · intro h
    ext a
    rw [mem_jetSpace, ← h]
    rfl
  · intro h g
    have heq := mem_jetSpace (diskUnitary g)
    rw [← h, diskUnitary.symm_apply_apply] at heq
    change (diskUnitary.symm (diskUnitary g) ∈ I Theta.K ↔ _) at heq
    rwa [diskUnitary.symm_apply_apply] at heq


#check cayley
#print axioms cayley
#check stripInv
#print axioms stripInv
#check stripInv_mem
#print axioms stripInv_mem
#check stripInv_edge
#print axioms stripInv_edge
#check stripB_stripInv
#print axioms stripB_stripInv
#check kernelExtension
#print axioms kernelExtension
#check kernelExtension_eq
#print axioms kernelExtension_eq
#check kernelExtension_edge
#print axioms kernelExtension_edge
#check kernel_arc_lower
#print axioms kernel_arc_lower
#check Radial.dm
#print axioms Radial.dm
#check Radial.point
#print axioms Radial.point
#check Radial.point_norm
#print axioms Radial.point_norm
#check Radial.parseval
#print axioms Radial.parseval
#check Radial.mean_limit
#print axioms Radial.mean_limit
#check Radial.arc_log_limit
#print axioms Radial.arc_log_limit
#check strip_regular
#print axioms strip_regular
#check fourier_order
#print axioms fourier_order
#check inner_order
#print axioms inner_order
#check inner_order_disk
#print axioms inner_order_disk
#check orbit_order_le
#print axioms orbit_order_le
#check orbit_jet_zero
#print axioms orbit_jet_zero
#check kernel_inner_arcs
#print axioms kernel_inner_arcs

#check jetSpace
#print axioms jetSpace
#check jetSpace_closed
#print axioms jetSpace_closed
#check mem_jetSpace
#print axioms mem_jetSpace
#check jetSpace_iff_order
#print axioms jetSpace_iff_order
#check jetSpace_invariant
#print axioms jetSpace_invariant
#check orbit_le_jetSpace
#print axioms orbit_le_jetSpace
#check residual_inner
#print axioms residual_inner

#check DiskInner.cyclic_iff_origin
#print axioms DiskInner.cyclic_iff_origin
#check jet_reduction
#print axioms jet_reduction

end HilbertPolya.Spectral.Translation
