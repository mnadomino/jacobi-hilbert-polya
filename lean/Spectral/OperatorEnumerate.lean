import Spectral.OperatorOrbit
import Spectral.ThetaMellin
import Spectral.XiEndpoint
import Spectral.XiGrowth
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! Enumerating the actual divisor with repetitions for paper/quotient.tex §2.4. -/

set_option autoImplicit false
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Real

namespace HilbertPolya.Spectral.Translation.Enumerate
open Arithmetic

abbrev Copies := Σ z : XiZeros, Fin (XiOrder z.val)

theorem countable_zeros : Countable XiZeros :=
  Set.countable_coe_iff.mpr (XiZeros_closed_discrete.1.isLindelof.countable_of_isDiscrete
    XiZeros_closed_discrete.2)

theorem countable_copies : Countable Copies := by
  have := countable_zeros
  unfold Copies
  infer_instance

private theorem equiv_of_infinite (hi : Infinite XiZeros) : Nonempty (ℕ ≃ Copies) := by
  let f : XiZeros → Copies := fun z => ⟨z,⟨0,XiZeros_orders z z.property⟩⟩
  have hf : Function.Injective f := fun _ _ h => congrArg Sigma.fst h
  have : Infinite Copies := Infinite.of_injective f hf
  have := countable_copies
  exact nonempty_equiv_of_countable

private theorem strip_left {z : ℂ} (hz : |z.im| < 1) : stripInv (stripB z) = z := by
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

private theorem inside (z : XiZeros) : |z.val.im| < 1 :=
  (Xi_strip _ z.property).trans_lt (by norm_num)

def points (e : ℕ ≃ Copies) (i : ℕ) : {w : ℂ // ‖w‖ < 1} :=
  ⟨stripB (e i).1.val, norm_stripB_lt_one _ (inside (e i).1)⟩

private def fiber (e : ℕ ≃ Copies) (z : XiZeros) : Finset ℕ :=
  Finset.univ.map (⟨fun j : Fin (XiOrder z.val) => e.symm ⟨z,j⟩, by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj (e.symm.injective h)).2⟩)

private theorem fiber_mem (e : ℕ ≃ Copies) (z : XiZeros) (i : ℕ) :
    i ∈ fiber e z ↔ stripB z = (points e i).val := by
  rw [fiber, Finset.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    change stripB z.val = stripB (e (e.symm ⟨z,j⟩)).1.val
    rw [e.apply_symm_apply]
  · intro h
    have hv : z = (e i).1 := by
      change stripB z.val = stripB (e i).1.val at h
      have hs := congrArg stripInv h
      rw [strip_left (inside z), strip_left (inside (e i).1)] at hs
      exact Subtype.ext hs
    subst z
    exact ⟨(e i).2,Finset.mem_univ _,e.symm_apply_apply i⟩

/-- Literal prefix criterion used by the staged Blaschke basis. -/
theorem counts (e : ℕ ≃ Copies) (z : ℂ) (hz : |z.im| < 1) :
    (∀ n, (∑ i ∈ Finset.range n, if stripB z = (points e i).val then 1 else 0) ≤ XiOrder z) ∧
    ∃ n, (∑ i ∈ Finset.range n, if stripB z = (points e i).val then 1 else 0) = XiOrder z := by
  by_cases h : z ∈ XiZeros
  · let s : XiZeros := ⟨z,h⟩
    have hc : (fiber e s).card = XiOrder z := by simp [fiber,s]
    have he (n : ℕ) :
        (∑ i ∈ Finset.range n, if stripB z = (points e i).val then 1 else 0) =
          (Finset.range n ∩ fiber e s).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_inter, fiber_mem, s]
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range (fiber e s)
    simp only [he]
    exact ⟨fun _ => (Finset.card_le_card Finset.inter_subset_right).trans_eq hc,
      n, by rw [Finset.inter_eq_right.mpr hn, hc]⟩
  · have hn (i : ℕ) : stripB z ≠ (points e i).val := by
      intro he
      have hs := congrArg stripInv he
      change stripInv (stripB z) = stripInv (stripB (e i).1.val) at hs
      rw [strip_left hz, strip_left (inside (e i).1)] at hs
      exact h (hs.symm ▸ (e i).1.property)
    have ho : XiOrder z = 0 := Nat.eq_zero_of_not_pos (mt (XiOrder_pos_iff z).mp h)
    simp [hn, ho]

private theorem decay : Tendsto (fun t : ℝ => ‖Xi t‖) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := jet_substrip_bound 0 (a := 0) zero_lt_one
  have ht : Tendsto (fun t : ℝ => π / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim := (((tendsto_translate_zero Theta.K).comp ht).sub_const Theta.K).norm.const_mul C
  simp only [sub_self, norm_zero, mul_zero, Function.comp_def] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t hpos
  have h := (jet 0 (t : ℂ) (by simp)).le_of_opNorm_le (hC t (by simp))
    (τ (π/t) Theta.K - Theta.K)
  have he : Complex.I * ↑(π/t) * (t : ℂ) = ↑π * Complex.I := by
    push_cast
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    field_simp
  rw [map_sub, jet_eq_iteratedDeriv, jet_eq_iteratedDeriv, iteratedDeriv_zero,
    iteratedDeriv_zero, fourier_translate, fourier_K, he, Complex.exp_pi_mul_I,
    neg_one_mul, show -Xi t - Xi t = -(2*Xi t) by ring, norm_neg, norm_mul, Complex.norm_two] at h
  linarith [norm_nonneg (Xi t)]

/- Adapt the finite factor argument of DiskQuotient directly in the Xi variable. -/
/-- Extend the quotient at the center by the value of its local analytic factor. -/
private theorem remove_order {f : ℂ → ℂ} {u : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (ho : analyticOrderAt f u = n) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, f w = (w - u)^n * g w) ∧ g u ≠ 0 := by
  obtain ⟨h, ha, hn, he⟩ := (hf.analyticAt u).analyticOrderAt_eq_natCast.mp ho
  simp only [smul_eq_mul] at he
  let g := fun w : ℂ ↦ if w = u then h u else f w / (w - u)^n
  have hoff (w : ℂ) (hw : w ≠ u) : (w - u)^n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr hw)
  refine ⟨g, ?_, ?_, by simpa [g] using hn⟩
  · intro w
    by_cases hw : w = u
    · subst w
      apply (ha.congr (g := g) ?_).differentiableAt
      filter_upwards [he] with x hx
      by_cases hxu : x = u
      · simp [g, hxu]
      · simp only [g, ite_eq_right hxu, hx, mul_div_cancel_left₀ _ (hoff x hxu)]
    · have hd : DifferentiableAt ℂ (fun x ↦ f x / (x - u)^n) w :=
        (hf w).div ((differentiableAt_id.sub_const u).pow n) (hoff w hw)
      apply hd.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hw] with x hx
      simp [g, hx]
  · intro w
    by_cases hw : w = u
    · subst w
      simpa [g] using he.self_of_nhds
    · simp only [g, ite_eq_right hw, mul_div_cancel₀ _ (hoff w hw)]

/-- At each new point the previous factors are units, so the order to remove
is still exactly the order of Xi in the parameter coordinate. -/
private theorem finite_quotient (S : Finset ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ w, Xi w = (∏ z ∈ S, (w - z)^XiOrder z) * g w) ∧
      ∀ z ∈ S, g z ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Xi, differentiable_Xi, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f, hf, he, hn⟩ := ih
    let P := fun w : ℂ ↦ ∏ z ∈ S, (w - z)^XiOrder z
    have hp : Differentiable ℂ P := by
      apply Differentiable.fun_finsetProd
      intro z _
      exact (differentiable_id.sub_const z).pow _
    have hne : P a ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro z hz
      apply pow_ne_zero
      apply sub_ne_zero.mpr
      intro e
      exact ha (e.symm ▸ hz)
    have ho : analyticOrderAt f a = (XiOrder a : ℕ∞) := by
      have h := analyticOrderAt_mul (hp.analyticAt a) (hf.analyticAt a)
      rw [← show Xi = P * f from funext he,
        (hp.analyticAt _).analyticOrderAt_eq_zero.mpr hne, zero_add] at h
      rw [← h, XiOrder, Nat.cast_analyticOrderNatAt (Xi_order_finite a)]
    obtain ⟨g, hg, eg, ng⟩ := remove_order hf ho
    refine ⟨g, hg, ?_, ?_⟩
    · intro w
      rw [he w, eg w, Finset.prod_insert ha, ← mul_assoc, mul_comm _ ((w - a)^XiOrder a)]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ng
      · intro h
        exact hn z hz (by rw [eg, h, mul_zero])

/- Pair the evaluation points to cancel the linear term of the Poisson kernel. -/
private theorem pair_bound (z w : ℂ) (hz : 2 * ‖w‖ < ‖z‖) :
    (herglotzRieszKernel 0 w z).re + (herglotzRieszKernel 0 (-w) z).re ≤
      2 + 8 * ‖w‖^2 / ‖z‖^2 := by
  have hp : 0 < ‖z‖ := by linarith [norm_nonneg w]
  have hsub : z - w ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; linarith [norm_nonneg w])
  have hadd : z + w ≠ 0 := by
    rw [← sub_neg_eq_add]
    exact sub_ne_zero.mpr (fun e => by rw [e,norm_neg] at hz; linarith [norm_nonneg w])
  have hden : ‖z‖^2/2 ≤ ‖z^2-w^2‖ := by
    have hn := norm_sub_norm_le (z^2) (w^2)
    rw [norm_pow,norm_pow] at hn
    nlinarith [norm_nonneg w]
  have he : herglotzRieszKernel 0 w z + herglotzRieszKernel 0 (-w) z =
      2 + 4*w^2/(z^2-w^2) := by
    simp only [herglotzRieszKernel_def, sub_zero, sub_neg_eq_add, ← sub_eq_add_neg, sq_sub_sq]
    field_simp
    ring
  rw [← Complex.add_re, he, Complex.add_re, show (2 : ℂ).re = 2 by norm_num]
  apply add_le_add le_rfl
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, div_le_div_iff₀
    (by linarith [sq_pos_of_pos hp] : 0 < ‖z^2-w^2‖) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hden (sq_nonneg ‖w‖)]

private theorem pair_mean {u : ℂ → ℝ} {R : ℝ} {w : ℂ} (hr : 2*‖w‖ < R)
    (hu : HarmonicOnNhd u (closedBall 0 R)) (hpos : ∀ z : ℂ, ‖z‖ = R → 0 ≤ u z) :
    u w + u (-w) ≤ (2 + 8 * ‖w‖^2 / R^2) * u 0 := by
  have hR : 0 < R := by linarith [norm_nonneg w]
  have hw : w ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]
    linarith [norm_nonneg w]
  have hw' : -w ∈ ball (0 : ℂ) R := by simpa using hw
  have hc : ContinuousOn u (sphere 0 R) := hu.continuousOn.mono sphere_subset_closedBall
  have hi (v : ℂ) (hv : v ∈ ball (0 : ℂ) R) :
      CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 v) • u) 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    refine ContinuousOn.smul ?_ hc
    simp only [Function.comp_def, herglotzRieszKernel_def, sub_zero]
    have hne : ∀ z ∈ sphere (0 : ℂ) R, z - v ≠ 0 := by
      intro z hz
      rw [mem_sphere, dist_zero_right] at hz
      rw [mem_ball, dist_zero_right] at hv
      exact sub_ne_zero.mpr (fun e ↦ by rw [e] at hz; linarith)
    fun_prop
  have hav : Real.circleAverage u 0 R = u 0 := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    rwa [abs_of_pos hR]
  let D := 2 + 8 * ‖w‖^2 / R^2
  rw [← hu.circleAverage_re_herglotzRieszKernel_smul hw,
    ← hu.circleAverage_re_herglotzRieszKernel_smul hw', ← Real.circleAverage_add (hi w hw) (hi _ hw')]
  refine le_trans (Real.circleAverage_mono ((hi w hw).add (hi _ hw'))
    ((hc.const_smul D).circleIntegrable hR.le) ?_) ?_
  · intro z hz
    rw [abs_of_pos hR, mem_sphere, dist_zero_right] at hz
    change (herglotzRieszKernel 0 w z).re * u z +
      (herglotzRieszKernel 0 (-w) z).re * u z ≤ D * u z
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hpos z hz)
    simpa only [hz] using pair_bound z w (hr.trans_eq hz.symm)
  · rw [Real.circleAverage_smul, hav, smul_eq_mul]

private theorem lower (g : ℂ → ℂ) (hd : Differentiable ℂ g) (hn : ∀ w, g w ≠ 0)
    (B : ℝ) (hb : ∀ w, B ≤ ‖w‖ → ‖g w‖ ≤ ‖Xi w‖) (w : ℂ) :
    2 * Real.log ‖g 0‖ ≤ Real.log ‖g w‖ + Real.log ‖g (-w)‖ := by
  obtain ⟨C,hC,h⟩ := growth_of_bounds theta_bound even_bound
  let K := 8 * ‖w‖^2
  let A := Real.log ‖g 0‖
  have h₁ : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h₂ : Tendsto (fun R : ℝ => A / R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hl := (((h₁.const_mul C).sub h₂).const_mul K).const_sub (2 * A)
  simp only [mul_zero, sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop B,
    eventually_gt_atTop (2 * ‖w‖)] with R h4 hB hr
  have hp : 0 < R := by linarith
  let M := C * R * Real.log R
  let u : ℂ → ℝ := fun z => M - Real.log ‖g z‖
  have hu : HarmonicOnNhd u (closedBall 0 R) := fun z _ =>
    (harmonicAt_const M).sub ((hd.analyticAt z).harmonicAt_log_norm (hn z))
  have hpos (z : ℂ) (hz : ‖z‖ = R) : 0 ≤ u z := by
    apply sub_nonneg.mpr
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn z))).mpr
    refine (hb z (by linarith)).trans ((h (R-2) (by linarith) z (by linarith)).trans ?_)
    rw [Real.exp_le_exp, show 2+(R-2) = R by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.log_nonneg (by linarith))
  have hh := pair_mean hr hu hpos
  change M - Real.log ‖g w‖ + (M - Real.log ‖g (-w)‖) ≤ (2 + K/R^2) * (M - A) at hh
  have he : K * (C * (Real.log R / R) - A / R^2) = K/R^2 * (M-A) := by
    unfold M
    field_simp
  rw [he]
  linarith

/-- A finite divisor would leave a nonvanishing entire quotient decaying at
both ends of the real axis, contradicting the paired logarithmic lower bound. -/
theorem infinite_zeros : Infinite XiZeros := by
  apply Set.infinite_coe_iff.mpr
  intro hf
  obtain ⟨g,hd,he,hg⟩ := finite_quotient hf.toFinset
  have hn (w : ℂ) : g w ≠ 0 := by
    intro hw
    have hx : w ∈ XiZeros := by
      change Xi w = 0
      rw [he, hw, mul_zero]
    exact hg w (hf.mem_toFinset.mpr hx) hw
  let B := (∑ z ∈ hf.toFinset, ‖z‖) + 1
  have hb (w : ℂ) (hw : B ≤ ‖w‖) : ‖g w‖ ≤ ‖Xi w‖ := by
    rw [he w, norm_mul]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [norm_prod]
    refine Finset.one_le_prod₀ fun z hz => ?_
    rw [norm_pow]
    apply one_le_pow₀
    have hs := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) hz
    unfold B at hw
    linarith [norm_sub_norm_le w z]
  have h0 := norm_pos_iff.mpr (hn 0)
  obtain ⟨t,ht,htB,ht0⟩ := ((decay.eventually (gt_mem_nhds h0)).and
    ((eventually_ge_atTop B).and (eventually_ge_atTop 0))).exists
  have h₁ := (hb t (by rwa [Complex.norm_of_nonneg ht0])).trans_lt ht
  have h₂ := hb (-↑t) (by rwa [norm_neg, Complex.norm_of_nonneg ht0])
  rw [Xi_neg] at h₂
  linarith [lower g hd hn B hb t, Real.log_lt_log (norm_pos_iff.mpr (hn t)) h₁,
    Real.log_lt_log (norm_pos_iff.mpr (hn (-↑t))) (h₂.trans_lt ht)]

def enumeration : ℕ ≃ Copies := (equiv_of_infinite infinite_zeros).some

def nodes := points enumeration

theorem node_eq (i : ℕ) : (nodes i).val = stripB (enumeration i).1.val := rfl

theorem parameter_mem (i : ℕ) : |(enumeration i).1.val.im| < 1 :=
  inside (enumeration i).1

theorem nodes_spec : ∀ z : ℂ, |z.im| < 1 →
    (∀ n, (∑ i ∈ Finset.range n, if stripB z = (nodes i).val then 1 else 0) ≤ XiOrder z) ∧
    ∃ n, (∑ i ∈ Finset.range n, if stripB z = (nodes i).val then 1 else 0) = XiOrder z :=
  counts enumeration

theorem eventually_exact (z : ℂ) (hz : |z.im| < 1) :
    ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, if stripB z = (nodes i).val then 1 else 0) =
      XiOrder z := by
  obtain ⟨hb,m,hm⟩ := nodes_spec z hz
  filter_upwards [eventually_ge_atTop m] with n hn
  exact le_antisymm (hb n) (hm.ge.trans (Finset.sum_le_sum_of_subset
    (Finset.range_mono hn)))

#check Copies
#print axioms Copies
#check countable_zeros
#print axioms countable_zeros
#check countable_copies
#print axioms countable_copies
#check points
#print axioms points
#check counts
#print axioms counts

#check infinite_zeros
#print axioms infinite_zeros
#check enumeration
#print axioms enumeration
#check nodes
#print axioms nodes
#check node_eq
#print axioms node_eq
#check parameter_mem
#print axioms parameter_mem
#check nodes_spec
#print axioms nodes_spec
#check eventually_exact
#print axioms eventually_exact

end HilbertPolya.Spectral.Translation.Enumerate
