import Spectral.OperatorOrbit
import Spectral.OperatorDomain
import Mathlib.Analysis.Complex.TaylorSeries

/-! Compression of bounded analytic strip symbols on the actual disk
coefficient model of the quotient, paper/quotient.tex §2.4. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real InnerProductSpace

namespace HilbertPolya.Spectral.Translation.Compression

/-- Orthogonal complement in the coefficient Hilbert space. -/
abbrev model : Submodule ℂ DiskSeq := (diskOrbit Theta.K)ᗮ

theorem orbit_eq_jetSpace : diskOrbit Theta.K = jetSpace := by
  ext a
  rw [mem_jetSpace, ← orbit_iff_jets]
  rfl

private theorem orth_mem (a : X) : diskUnitary a ∈ model ↔ a ∈ (I Theta.K)ᗮ := by
  rw [model, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h g hg
    have hm : diskUnitary g ∈ diskOrbit Theta.K := by
      change diskUnitary.symm (diskUnitary g) ∈ I Theta.K
      rwa [diskUnitary.symm_apply_apply]
    rw [← diskUnitary.inner_map_map]
    exact h _ hm
  · intro h b hb
    rw [← diskUnitary.symm.inner_map_map, diskUnitary.symm_apply_apply]
    exact h _ hb

private def orthEquiv : ↥(I Theta.K)ᗮ ≃ₗᵢ[ℂ] ↥model where
  toFun a := ⟨diskUnitary a.val, (orth_mem _).mpr a.property⟩
  invFun b := ⟨diskUnitary.symm b.val, (orth_mem _).mp
    (by rw [diskUnitary.apply_symm_apply]; exact b.property)⟩
  left_inv a := Subtype.ext (diskUnitary.symm_apply_apply a.val)
  right_inv b := Subtype.ext (diskUnitary.apply_symm_apply b.val)
  map_add' a b := Subtype.ext (map_add diskUnitary a.val b.val)
  map_smul' c a := Subtype.ext (map_smul diskUnitary c a.val)
  norm_map' a := diskUnitary.norm_map a.val

def unitary : Y Theta.K ≃ₗᵢ[ℂ] ↥model :=
  (I Theta.K).quotientEquivOrthogonal.trans orthEquiv

theorem unitary_symm (b : model) : unitary.symm b = q Theta.K (diskUnitary.symm b.val) :=
  (I Theta.K).quotientEquivOrthogonal_symm_eq_mk _ (orthEquiv.symm b).property

theorem residual (a : DiskSeq) :
    a - (model.orthogonalProjectionOnto a).val ∈ diskOrbit Theta.K := by
  have hc : IsClosed (diskOrbit Theta.K : Set DiskSeq) := diskOrbit_closed _
  have := hc.completeSpace_coe
  have h := Submodule.sub_starProjection_mem_orthogonal (K := (diskOrbit Theta.K)ᗮ) a
  rw [Submodule.orthogonal_orthogonal] at h
  exact h

theorem unitary_q (g : X) :
    unitary (q Theta.K g) = model.orthogonalProjectionOnto (diskUnitary g) := by
  apply unitary.symm.injective
  rw [unitary.symm_apply_apply, unitary_symm, ← sub_eq_zero, ← map_sub, q_zero_iff]
  have h := residual (diskUnitary g)
  change diskUnitary.symm (_ - _) ∈ I Theta.K at h
  rwa [map_sub, diskUnitary.symm_apply_apply] at h

private theorem strip_inv {z : ℂ} (hz : |z.im| < 1) : stripInv (stripB z) = z := by
  have hc := strip_cosh_ne_zero z hz
  have he : cayley (stripB z) = Complex.exp (↑(π/2 : ℝ)*z) := by
    rw [cayley, stripB, Complex.tanh_eq_sinh_div_cosh, one_add_div hc, one_sub_div hc,
      div_div_div_cancel_right₀ hc, Complex.cosh_add_sinh, Complex.cosh_sub_sinh,
      Complex.exp_neg, div_inv_eq_mul, ← Complex.exp_add]
    congr 1
    unfold stripD
    push_cast
    ring
  have hb : |(↑(π/2 : ℝ)*z : ℂ).im| < π := by
    rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re, abs_mul,
      abs_of_pos (by positivity : 0 < π/2)]
    exact (mul_lt_of_lt_one_right (by positivity) hz).trans (by linarith [Real.pi_pos])
  rw [stripInv, he, Complex.log_exp (abs_lt.mp hb).1 (abs_lt.mp hb).2.le,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]

private theorem analytic_inv {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ stripInv w := by
  have hn : 1 - w ≠ 0 := sub_ne_zero.mpr (by intro h; simp [← h] at hw)
  have hp : 0 < (cayley w).re := by
    have he : (cayley w).re = poissonKernel 0 w 1 := by
      simp [poissonKernel_eq_re_herglotzRieszKernel, herglotzRieszKernel_def, cayley]
    rw [he,
      poissonKernel_def, sub_zero, sub_zero, norm_one, one_pow]
    exact div_pos (by nlinarith [norm_nonneg w]) (pow_pos (norm_pos_iff.mpr hn) _)
  have hc : AnalyticAt ℂ cayley w :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hn
  exact (hc.clog (Complex.mem_slitPlane_iff.mpr (.inl hp))).div analyticAt_const
    (Complex.ofReal_ne_zero.mpr (by positivity))

private theorem squares (a : DiskSeq) : HasSum (fun n : ℕ => ‖a n‖^2) (‖a‖^2) := by
  simpa using lp.hasSum_norm (by norm_num) a

private theorem radial_int (a : DiskSeq) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    Integrable (fun x => ‖diskEval a (Radial.point r x)‖^2) Radial.dm := by
  have hc : Continuous (Radial.point r) := continuous_const.mul AddCircle.continuous_toCircle.subtype_val
  have h := (analyticOnNhd_diskEval a).continuousOn.comp_continuous hc
    (fun x => (Radial.point_norm hr.le x).trans_lt h1)
  exact (h.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem rotated_le (a b : DiskSeq) (M : ℝ) {r : ℝ} (hr : 0 < r) (h1 : r < 1)
    (hb : ∀ w : ℂ, ‖w‖ < 1 → ‖diskEval b w‖ ≤ M * ‖diskEval a (r*w)‖) :
    ‖b‖^2 ≤ (M*‖a‖)^2 := by
  apply le_of_tendsto (Radial.mean_limit b)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht h0
  have ht' : t < 1 := ht
  have hp : 0 < r*t := mul_pos hr h0
  have hl := (mul_lt_of_lt_one_right hr ht').trans h1
  have hi := radial_int a hp hl
  have he : ∀ x, ‖diskEval b (Radial.point t x)‖^2 ≤
      M^2 * ‖diskEval a (Radial.point (r*t) x)‖^2 := by
    intro x
    have hw := hb _ ((Radial.point_norm h0.le x).trans_lt ht')
    have eq : Radial.point (r*t) x = r * Radial.point t x := by
      rw [Radial.point, Radial.point, Complex.ofReal_mul, mul_assoc]
    rw [eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _
  refine (integral_mono (radial_int b h0 ht') (hi.const_mul _) he).trans ?_
  rw [integral_const_mul, Radial.parseval a hp.le hl, mul_pow, ← (squares a).tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h (n : ℕ) : ‖a n * (↑(r*t) : ℂ)^n‖^2 ≤ ‖a n‖^2 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hp.le]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hp.le _))
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hp.le hl.le)) _
  exact (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) h
    (squares a).summable).tsum_le_tsum h (squares a).summable

private theorem sq_of_sum {c : ℕ → ℂ} (h : Summable c) :
    Summable (fun n => ‖c n‖^2) := by
  have hs := h.norm
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => ?_) (hs.mul_left (∑' n, ‖c n‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum n (fun _ _ => norm_nonneg _)) (norm_nonneg _)

private theorem coeff_bound {c : ℕ → ℂ} {F : ℂ → ℂ}
    (hs : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n => c n * w^n) (F w))
    (a : DiskSeq) {M : ℝ} (hb : ∀ w : ℂ, ‖w‖ < 1 → ‖F w‖ ≤ M * ‖diskEval a w‖)
    (s : Finset ℕ) : ∑ n ∈ s, ‖c n‖^2 ≤ (M * ‖a‖)^2 := by
  let p := fun r : ℝ => ∑ n ∈ s, ‖c n * (r:ℂ)^n‖^2
  have hc : Continuous p := by unfold p; fun_prop
  have hlim : Tendsto p (𝓝[<] 1) (𝓝 (∑ n ∈ s, ‖c n‖^2)) := by
    simpa [p] using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Iio 1))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr h0
  have hr' : r < 1 := hr
  have hn : ‖(r:ℂ)‖ < 1 := (Complex.norm_of_nonneg h0.le).trans_lt hr'
  let b : DiskSeq := ⟨fun n => c n * (r:ℂ)^n, memℓp_gen (by
    simpa using sq_of_sum (hs _ hn).summable)⟩
  have he : ∑ n ∈ s, ‖b n‖^2 ≤ ‖b‖^2 := by
    rw [← (squares b).tsum_eq]
    exact (squares b).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
  refine he.trans (rotated_le a b M h0 hr' ?_)
  intro w hw
  have ht : ‖(r:ℂ)*w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt hn
  have hbw : diskEval b w = F (r*w) := by
    apply (diskEval_hasSum b hw).unique
    have hh := hs _ ht
    simp only [mul_pow, ← mul_assoc] at hh
    exact hh
  rw [hbw]
  exact hb _ ht


/-- Analyticity and any uniform modulus bound on the open strip. -/
structure Symbol (h : ℂ → ℂ) (M : ℝ) : Prop where
  analytic : ∀ z : ℂ, |z.im| < 1 → AnalyticAt ℂ h z
  bound : ∀ z : ℂ, |z.im| < 1 → ‖h z‖ ≤ M

namespace Symbol
variable {h g : ℂ → ℂ} {M N : ℝ}

theorem nn (hh : Symbol h M) : 0 ≤ M := (norm_nonneg _).trans (hh.bound 0 (by simp))

theorem mul (hh : Symbol h M) (hg : Symbol g N) : Symbol (h*g) (M*N) where
  analytic z hz := (hh.analytic z hz).mul (hg.analytic z hz)
  bound z hz := by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hh.bound z hz) (hg.bound z hz) (norm_nonneg _) hh.nn

private theorem exists_mult (hh : Symbol h M) (a : DiskSeq) :
    ∃ b : DiskSeq, ‖b‖ ≤ M * ‖a‖ ∧
      ∀ w : ℂ, ‖w‖ < 1 → diskEval b w = h (stripInv w) * diskEval a w := by
  let F := (h ∘ stripInv) * diskEval a
  have hd : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro w hw
    have ht : ‖w‖ < 1 := by simpa using hw
    exact (((hh.analytic _ (stripInv_mem ht)).comp (analytic_inv ht)).mul
      (analyticOnNhd_diskEval a w ht)).differentiableAt.differentiableWithinAt
  let c := fun n : ℕ => (↑(Nat.factorial n) : ℂ)⁻¹ * iteratedDeriv n F 0
  have hs (w : ℂ) (hw : ‖w‖ < 1) : HasSum (fun n => c n * w^n) (F w) := by
    have ht := Complex.hasSum_taylorSeries_on_ball hd (z := w) (by simpa using hw)
    simpa only [c, sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using ht
  have ht (w : ℂ) (hw : ‖w‖ < 1) : ‖F w‖ ≤ M * ‖diskEval a w‖ := by
    rw [show F w = h (stripInv w) * diskEval a w from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (hh.bound _ (stripInv_mem hw)) (norm_nonneg _)
  have hsum := coeff_bound hs a ht
  have hn : (0 : ℕ → ℝ) ≤ fun n => ‖c n‖^2 := fun _ => sq_nonneg _
  let b : DiskSeq := ⟨c, memℓp_gen (by simpa using summable_of_sum_le hn hsum)⟩
  refine ⟨b, ?_, fun w hw => (diskEval_hasSum b hw).unique (hs w hw)⟩
  have hb : ‖b‖^2 ≤ (M * ‖a‖)^2 := (squares b).tsum_eq.symm.le.trans
    (Real.tsum_le_of_sum_le hn hsum)
  nlinarith [mul_nonneg hh.nn (norm_nonneg a)]

private def act (hh : Symbol h M) (a : DiskSeq) := (hh.exists_mult a).choose

private theorem eval_act (hh : Symbol h M) (a : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (hh.act a) w = h (stripInv w) * diskEval a w :=
  (hh.exists_mult a).choose_spec.2 w hw

def mult (hh : Symbol h M) : DiskSeq →L[ℂ] DiskSeq := by
  let m : DiskSeq →ₗ[ℂ] DiskSeq :=
    { toFun := hh.act
      map_add' := by
        intro a b
        apply diskEval_ext
        intro z hz
        have hw := norm_stripB_lt_one z hz
        rw [hh.eval_act _ hw]
        simp only [← diskEvalCLM_apply _ hw, map_add]
        simp only [diskEvalCLM_apply, hh.eval_act _ hw, mul_add]
      map_smul' := by
        intro c a
        apply diskEval_ext
        intro z hz
        have hw := norm_stripB_lt_one z hz
        rw [hh.eval_act _ hw]
        simp only [← diskEvalCLM_apply _ hw, map_smul, smul_eq_mul, RingHom.id_apply]
        simp only [diskEvalCLM_apply, hh.eval_act _ hw]
        ring }
  exact m.mkContinuous M fun a => (hh.exists_mult a).choose_spec.1

theorem eval_mult (hh : Symbol h M) (a : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (hh.mult a) w = h (stripInv w) * diskEval a w := hh.eval_act a hw

theorem eval_mult_strip (hh : Symbol h M) (a : DiskSeq) {z : ℂ} (hz : |z.im| < 1) :
    diskEval (hh.mult a) (stripB z) = h z * diskEval a (stripB z) := by
  rw [hh.eval_mult _ (norm_stripB_lt_one z hz), strip_inv hz]

theorem norm_mult (hh : Symbol h M) : ‖hh.mult‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hh.nn fun a => (hh.exists_mult a).choose_spec.1

theorem mult_mul (hh : Symbol h M) (hg : Symbol g N) :
    (hh.mul hg).mult = hh.mult ∘L hg.mult := by
  apply ContinuousLinearMap.ext
  intro a
  apply diskEval_ext
  intro z hz
  rw [ContinuousLinearMap.comp_apply, (hh.mul hg).eval_mult_strip _ hz,
    hh.eval_mult_strip _ hz, hg.eval_mult_strip _ hz, Pi.mul_apply, mul_assoc]

theorem invariant (hh : Symbol h M) {a : DiskSeq} (ha : a ∈ diskOrbit Theta.K) :
    hh.mult a ∈ diskOrbit Theta.K := by
  obtain ⟨e,he,hr,_⟩ := kernel_inner_arcs
  rw [← hr] at ha ⊢
  obtain ⟨b,rfl⟩ := ha
  refine ⟨hh.mult b, ?_⟩
  change he.mult _ = hh.mult (he.mult b)
  apply diskEval_ext
  intro z hz
  have hw := norm_stripB_lt_one z hz
  rw [he.eval_mult _ hw, hh.eval_mult _ hw, hh.eval_mult _ hw, he.eval_mult _ hw]
  ring

/-- Compression by the actual coefficient-space orthogonal projection. -/
def L (hh : Symbol h M) : model →L[ℂ] model :=
  model.orthogonalProjectionOnto ∘L hh.mult ∘L model.subtypeL

theorem L_apply (hh : Symbol h M) (a : model) :
    hh.L a = model.orthogonalProjectionOnto (hh.mult a.val) := rfl

theorem norm_L (hh : Symbol h M) : ‖hh.L‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hh.nn fun a => ?_
  exact (model.norm_orthogonalProjectionOnto_apply_le (hh.mult a.val)).trans
    (hh.mult.le_of_opNorm_le hh.norm_mult a.val)

theorem L_project (hh : Symbol h M) (a : DiskSeq) :
    hh.L (model.orthogonalProjectionOnto a) = model.orthogonalProjectionOnto (hh.mult a) := by
  have he := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
    (hh.invariant (residual a))
  rw [map_sub, map_sub, sub_eq_zero] at he
  exact he.symm

theorem L_mul (hh : Symbol h M) (hg : Symbol g N) :
    (hh.mul hg).L = hh.L ∘L hg.L := by
  apply ContinuousLinearMap.ext
  intro a
  rw [ContinuousLinearMap.comp_apply, hg.L_apply, hh.L_project,
    (hh.mul hg).L_apply, hh.mult_mul hg, ContinuousLinearMap.comp_apply]

end Symbol

#check Symbol
#print axioms Symbol
#check Symbol.nn
#print axioms Symbol.nn
#check Symbol.mul
#print axioms Symbol.mul
#check Symbol.mult
#print axioms Symbol.mult
#check Symbol.eval_mult
#print axioms Symbol.eval_mult
#check Symbol.eval_mult_strip
#print axioms Symbol.eval_mult_strip
#check Symbol.norm_mult
#print axioms Symbol.norm_mult
#check Symbol.mult_mul
#print axioms Symbol.mult_mul
#check Symbol.invariant
#print axioms Symbol.invariant
#check Symbol.L
#print axioms Symbol.L
#check Symbol.L_apply
#print axioms Symbol.L_apply
#check Symbol.norm_L
#print axioms Symbol.norm_L
#check Symbol.L_project
#print axioms Symbol.L_project
#check Symbol.L_mul
#print axioms Symbol.L_mul

private theorem outside {v z : ℂ} (hv : 1 < v.im) (hz : |z.im| < 1) :
    z - v ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne Complex.im ((le_abs_self _).trans_lt
      (hz.trans hv)).ne)

theorem resolvent_symbol {v : ℂ} (hv : 1 < v.im) :
    Symbol (fun z => (z - v)⁻¹) (v.im - 1)⁻¹ where
  analytic z hz := (analyticAt_id.sub analyticAt_const).inv (outside hv hz)
  bound z hz := by
    rw [norm_inv]
    apply inv_anti₀ (sub_pos.mpr hv)
    have h := (abs_le.mp (Complex.abs_im_le_norm (z - v))).1
    rw [Complex.sub_im] at h
    linarith [(abs_lt.mp hz).2]

private def ev (z : ℂ) (hz : |z.im| < 1) : X →L[ℂ] ℂ :=
  diskEvalCLM (stripB z) (norm_stripB_lt_one z hz) ∘L
    diskUnitary.toLinearIsometry.toContinuousLinearMap

private theorem ev_eq {z : ℂ} (hz : |z.im| < 1) (a : X) :
    ev z hz a = diskEval (diskUnitary a) (stripB z) :=
  diskEvalCLM_apply _ _ _

private theorem ev_H {z : ℂ} (hz : |z.im| < 1) (x : domainH) :
    ev z hz (H x) = z * ev z hz x.val := by
  obtain ⟨d,hd⟩ := mem_domainH.mp x.property
  have h1 : HasDerivAt (fun t => ev z hz (τ t x.val)) (ev z hz (-d)) 0 :=
    ((ev z hz).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => ev z hz (τ t x.val))
      (Complex.I * z * ev z hz x.val) 0 := by
    have he : (fun t : ℝ => ev z hz (τ t x.val)) =
        fun t : ℝ => Complex.exp (Complex.I*t*z) * ev z hz x.val := by
      funext t
      rw [ev_eq hz, ev_eq hz, diskUnitary_translate _ _ _ hz]
    rw [he]
    simpa using ((((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul Complex.I).mul_const z).cexp.mul_const
      (ev z hz x.val))
  have h := h1.unique h2
  rw [map_neg] at h
  rw [H_eq x hd, map_smul, smul_eq_mul, neg_eq_iff_eq_neg.mp h]
  rw [show Complex.I * -(Complex.I * z * ev z hz x.val) =
    -(Complex.I * Complex.I) * (z * ev z hz x.val) by ring, Complex.I_mul_I]
  simp

theorem mult_DH {v : ℂ} (hv : 1 < v.im) (x : X) :
    (resolvent_symbol hv).mult (diskUnitary x) = diskUnitary (DH v hv x) := by
  apply diskEval_ext
  intro z hz
  rw [(resolvent_symbol hv).eval_mult_strip _ hz, ← ev_eq hz, ← ev_eq hz,
    inv_mul_eq_iff_eq_mul₀ (outside hv hz)]
  have h := congrArg (ev z hz) (H_DH hv x)
  rw [map_sub, map_smul, smul_eq_mul, ev_H hz] at h
  rw [sub_mul]
  exact h.symm

/-- The strong Laplace resolvent on the original quotient is exactly
the compression of the analytic reciprocal symbol. -/
theorem unitary_D {v : ℂ} (hv : 1 < v.im) (y : Y Theta.K) :
    unitary (D Theta.K v hv y) = (resolvent_symbol hv).L (unitary y) := by
  obtain ⟨x,rfl⟩ := q_surj _ y
  rw [D_q, unitary_q, unitary_q, Symbol.L_project, mult_DH]

#check resolvent_symbol
#print axioms resolvent_symbol
#check mult_DH
#print axioms mult_DH
#check unitary_D
#print axioms unitary_D


#check unitary
#print axioms unitary
#check unitary_symm
#print axioms unitary_symm
#check unitary_q
#print axioms unitary_q
#check residual
#print axioms residual
#check model
#print axioms model
#check orbit_eq_jetSpace
#print axioms orbit_eq_jetSpace

end HilbertPolya.Spectral.Translation.Compression
