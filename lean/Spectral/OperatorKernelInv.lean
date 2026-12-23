import Spectral.OperatorInvert
import Spectral.OperatorConvolution

/-! The integral kernel of paper/introduction.tex (1.2) and the distributional
calculation in paper/quotient.tex §2.5. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace HilbertPolya.Spectral.Translation.OperatorKernelInv
open Theta (kernel kernel_pos kernel_neg continuous_kernel integrable_kernel integrable_exp_kernel)
open OperatorInvert

def c : ℝ := ∫ x, kernel x

theorem c_pos : 0 < c := Theta.integral_kernel_pos

def positiveBranch (x : ℝ) : ℝ := c⁻¹ * ∫ u in Ioi x, (u-x)*kernel u

def slope (x : ℝ) : ℝ := -c⁻¹ * ∫ u in Ioi x, kernel u

def v (x : ℝ) : ℝ := positiveBranch |x|

theorem v_eq (x : ℝ) : v x = c⁻¹ * ∫ u in Ioi |x|, (u-|x|)*kernel u := rfl

theorem v_neg (x : ℝ) : v (-x) = v x := by simp [v]

private theorem moment : Integrable (fun u => u * kernel u) := by
  refine (integrable_exp_kernel 1).mono' (continuous_id.mul continuous_kernel).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (kernel_pos _), one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |u|]) (kernel_pos u).le

private theorem moment_shift (x : ℝ) : Integrable (fun u => (u-x)*kernel u) := by
  simpa only [sub_mul] using! moment.sub (integrable_kernel.const_mul x)

private theorem tail_deriv {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f) (x : ℝ) :
    HasDerivAt (fun t => ∫ u in Ioi t, f u) (-f x) x := by
  have ht : (fun t => ∫ u in Ioi t, f u) =
      fun t => (∫ u in Ioi (0:ℝ), f u) - ∫ u in (0 : ℝ)..t, f u := by
    funext t
    exact eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi hi.integrableOn hi.integrableOn)
  rw [ht]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

theorem branch_deriv (x : ℝ) : HasDerivAt positiveBranch (slope x) x := by
  have he : positiveBranch = fun t => c⁻¹ * ((∫ u in Ioi t, u * kernel u) -
      t * ∫ u in Ioi t, kernel u) := by
    funext t
    unfold positiveBranch
    simp only [sub_mul]
    rw [integral_sub moment.integrableOn (integrable_kernel.const_mul t).integrableOn,
      integral_const_mul]
  rw [he]
  have h := ((tail_deriv (continuous_id.mul continuous_kernel) moment x).sub
    ((hasDerivAt_id' x).mul (tail_deriv continuous_kernel integrable_kernel x))).const_mul c⁻¹
  convert h using 1
  · rfl
  unfold slope
  simp only [id_eq, Pi.mul_apply]
  ring

theorem slope_deriv (x : ℝ) : HasDerivAt slope (c⁻¹ * kernel x) x := by
  simpa only [slope, neg_mul_neg] using!
    (tail_deriv continuous_kernel integrable_kernel x).const_mul (-c⁻¹)

theorem continuous_v : Continuous v :=
  (continuous_iff_continuousAt.mpr fun x => (branch_deriv x).continuousAt).comp continuous_abs

private theorem split_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) :
    (∫ t, f t) = (∫ t in Ioi (0:ℝ), f t) + ∫ t in Ioi (0:ℝ), f (-t) := by
  rw [integral_comp_neg_Ioi,neg_zero]
  simpa only [compl_Ioi] using
    (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf).symm

theorem slope_zero : slope 0 = -(1/2) := by
  have hc : c = (∫ u in Ioi (0:ℝ), kernel u) + ∫ u in Ioi (0:ℝ), kernel u := by
    simpa only [kernel_neg,c] using split_integral integrable_kernel
  have hn := c_pos.ne'
  unfold slope
  field_simp
  linarith

theorem v_right : HasDerivWithinAt v (-(1/2)) (Ici 0) 0 := by
  rw [← slope_zero]
  apply (branch_deriv 0).hasDerivWithinAt.congr
  · intro x hx
    simp [v,abs_of_nonneg (mem_Ici.mp hx)]
  · simp [v]

theorem v_left : HasDerivWithinAt v (1/2) (Iic 0) 0 := by
  have h : HasDerivAt (fun t => positiveBranch (-t)) (1/2) 0 := by
    simpa [slope_zero] using! (branch_deriv (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  apply h.hasDerivWithinAt.congr
  · intro x hx
    simp [v,abs_of_nonpos (mem_Iic.mp hx)]
  · simp [v]

#check c
#print axioms c
#check c_pos
#print axioms c_pos
#check v
#print axioms v
#check v_eq
#print axioms v_eq
#check v_neg
#print axioms v_neg
#check branch_deriv
#print axioms branch_deriv
#check slope_deriv
#print axioms slope_deriv
#check continuous_v
#print axioms continuous_v
#check slope_zero
#print axioms slope_zero
#check v_right
#print axioms v_right
#check v_left
#print axioms v_left

private def major := ∫ u : ℝ, exp (3*|u|) * kernel u

private theorem tail_le {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (hf : Integrable f)
    (hb : ∀ u, x < u → ‖f u‖ ≤ exp u * kernel u) (a : ℝ) :
    ‖a * ∫ u in Ioi x, f u‖ * exp x ≤ ‖a‖ * major * exp (-x) := by
  have hi := integrable_exp_kernel 3
  have h : (∫ u in Ioi x, ‖f u‖) ≤ exp (-2*x) * major := by
    refine (setIntegral_mono_on hf.norm.integrableOn
      (hi.const_mul (exp (-2*x))).integrableOn measurableSet_Ioi ?_).trans ?_
    · intro u hu
      have hu' : x < u := hu
      refine (hb u hu').trans ?_
      rw [← mul_assoc, ← Real.exp_add, abs_of_pos (hx.trans_lt hu')]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (kernel_pos u).le
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
        (ae_of_all _ fun u => mul_nonneg (Real.exp_pos _).le (kernel_pos u).le)) (Real.exp_pos _).le
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_integral_le_integral_norm _).trans h) (norm_nonneg a)) (Real.exp_pos x).le).trans_eq ?_
  rw [show -x = -2*x+x by ring, Real.exp_add]
  ring

private theorem exp_abs_neg : Integrable (fun x : ℝ => exp (-|x|)) := by
  rw [← integrableOn_univ, ← show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi,
    integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1) 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  · refine (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)<0) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (mem_Ioi.mp hx)]

theorem v_weight : Integrable (fun x => ‖v x‖ * exp |x|) := by
  refine (exp_abs_neg.const_mul (‖c⁻¹‖ * major)).mono'
    (continuous_v.norm.mul continuous_abs.rexp).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖v x‖ * exp |x|)]
  refine tail_le (abs_nonneg x) (moment_shift |x|) ?_ c⁻¹
  intro u hu
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (kernel_pos _),
    abs_of_pos (sub_pos.mpr hu)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u,abs_nonneg x])
    (kernel_pos _).le

theorem slope_weight : Integrable (fun x => ‖slope |x|‖ * exp |x|) := by
  have hs : Continuous slope := continuous_iff_continuousAt.mpr fun x => (slope_deriv x).continuousAt
  refine (exp_abs_neg.const_mul (‖-c⁻¹‖ * major)).mono'
    ((hs.comp continuous_abs).norm.mul continuous_abs.rexp).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖slope |x|‖ * exp |x|)]
  refine tail_le (abs_nonneg x) integrable_kernel ?_ (-c⁻¹)
  intro u hu
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _)]
  exact le_mul_of_one_le_left (kernel_pos u).le (Real.one_le_exp_iff.mpr
    ((abs_nonneg x).trans hu.le))

theorem kernel_weight : Integrable (fun x => ‖kernel x‖ * exp |x|) := by
  simpa only [one_mul, mul_one, Real.norm_eq_abs, abs_of_pos (kernel_pos _), mul_comm] using
    integrable_exp_kernel 1

def vc (x : ℝ) : ℂ := v x

theorem vc_bound : Integrable (fun x => ‖vc x‖ * exp |x|) := by
  simpa only [vc,Complex.norm_real] using v_weight

#check v_weight
#print axioms v_weight
#check slope_weight
#print axioms slope_weight
#check kernel_weight
#print axioms kernel_weight
#check vc
#print axioms vc
#check vc_bound
#print axioms vc_bound

theorem weighted_v : Weighted.Kernel vc :=
  ⟨(Complex.continuous_ofReal.comp continuous_v).aestronglyMeasurable, vc_bound⟩

section Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Growth permitted for each of the three test functions. -/
def Test (f : ℝ → E) : Prop :=
  Continuous f ∧ ∃ B : ℝ, ∀ t : ℝ, ‖f t‖ ≤ exp |t| * B

variable {f g h : ℝ → E}

theorem Test.integral (hf : Test f) {a : ℝ → ℝ} (ha : Continuous a)
    (hi : Integrable (fun t => ‖a t‖ * exp |t|)) :
    Integrable (fun t => a t • f t) := by
  obtain ⟨hc,B,hB⟩ := hf
  refine (hi.mul_const B).mono' (ha.smul hc).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)

private theorem branch_int (hf : Test f) :
    IntegrableOn (fun t => positiveBranch t • f t) (Ioi 0) := by
  refine (hf.integral continuous_v v_weight).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp [v,abs_of_pos (mem_Ioi.mp hx)]

private theorem slope_int (hf : Test f) :
    IntegrableOn (fun t => slope t • f t) (Ioi 0) := by
  have hc : Continuous slope := continuous_iff_continuousAt.mpr fun t => (slope_deriv t).continuousAt
  refine (hf.integral (a := fun x => slope |x|) (hc.comp continuous_abs)
    slope_weight).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp [abs_of_pos (mem_Ioi.mp hx)]

private theorem half_identity [CompleteSpace E] (hf : Test f) (hg : Test g) (hh : Test h)
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (h t) t) :
    (∫ t in Ioi (0:ℝ), v t • h t) - c⁻¹ • (∫ t in Ioi (0:ℝ), kernel t • f t) =
      slope 0 • f 0 - v 0 • g 0 := by
  let W := fun t => positiveBranch t • g t - slope t • f t
  let d := fun t => v t • h t - c⁻¹ • (kernel t • f t)
  have hd (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivAt W (d t) t := by
    have hb := ((branch_deriv t).smul (dg t)).sub ((slope_deriv t).smul (df t))
    have he : positiveBranch t • h t + slope t • g t -
        (slope t • g t + (c⁻¹ * kernel t) • f t) = d t := by
      unfold d v
      rw [abs_of_nonneg ht,mul_smul]
      abel
    rw [he] at hb
    exact hb
  have hW : IntegrableOn W (Ioi 0) := (branch_int hg).sub (slope_int hf)
  have hv : IntegrableOn (fun t => v t • h t) (Ioi 0) :=
    (hh.integral continuous_v v_weight).integrableOn
  have hk : IntegrableOn (fun t => c⁻¹ • (kernel t • f t)) (Ioi (0:ℝ)) :=
    ((hf.integral continuous_kernel kernel_weight).smul c⁻¹).integrableOn
  have hi : IntegrableOn d (Ioi 0) := hv.sub hk
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hd t (mem_Ici.mpr (mem_Ioi.mp ht).le)) hi hW
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  unfold d W at he
  rw [integral_sub hv hk, integral_smul,zero_sub,neg_sub] at he
  simpa only [v,abs_zero] using he

omit [NormedSpace ℝ E] in
private theorem flip_test (hf : Test f) : Test (fun t => f (-t)) := by
  obtain ⟨hc,B,hB⟩ := hf
  exact ⟨hc.comp continuous_neg, B, fun t => by simpa only [abs_neg] using hB (-t)⟩

/-- The distribution v″ = K/c − δ₀ tested on a twice differentiable function
with at most exponential growth, including Banach-valued translation orbits. -/
theorem distribution [CompleteSpace E] (hf : Test f) (hg : Test g) (hh : Test h)
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (h t) t) :
    (∫ t, v t • h t) = c⁻¹ • (∫ t, kernel t • f t) - f 0 := by
  have hn : Test (fun t => -g (-t)) := by
    obtain ⟨hc,B,hB⟩ := flip_test hg
    exact ⟨hc.neg,B,fun t => by simpa only [norm_neg] using hB t⟩
  have hl := half_identity (flip_test hf) hn (flip_test hh)
    (fun t => by
      simpa only [neg_smul,one_smul] using! (df (-t)).scomp t (hasDerivAt_id' t).neg)
    (fun t => by
      simpa only [neg_smul,one_smul,neg_neg] using!
        ((dg (-t)).scomp t (hasDerivAt_id' t).neg).neg)
  simp only [neg_zero,smul_neg,sub_neg_eq_add] at hl
  have hr := half_identity hf hg hh df dg
  rw [split_integral (hh.integral continuous_v v_weight),
    split_integral (hf.integral continuous_kernel kernel_weight)]
  simp only [v_neg,kernel_neg,smul_add]
  have he : slope 0 • f 0 + slope 0 • f 0 = -f 0 := by
    rw [← add_smul, slope_zero, show -(1/2 : ℝ) + -(1/2) = -1 by norm_num,neg_one_smul]
  rw [← neg_add_eq_sub, ← he]
  linear_combination (norm := abel) hr + hl

end Distribution

#check weighted_v
#print axioms weighted_v
#check Test
#print axioms Test
#check Test.integral
#print axioms Test.integral
#check distribution
#print axioms distribution

theorem v_pos (x : ℝ) : 0 < v x := by
  rw [v_eq]
  apply mul_pos (inv_pos.mpr c_pos)
  have h (u : ℝ) (hu : u ∈ Ioi |x|) : 0 < (u-|x|)*kernel u :=
    mul_pos (sub_pos.mpr hu) (kernel_pos _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => (h u hu).le))
    (moment_shift |x|).integrableOn).mpr
  apply lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi |x|).Nonempty))
  exact measure_mono (fun u hu => ⟨(h u hu).ne',hu⟩)

open scoped ContDiff in
theorem distribution_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ t, v t • deriv (deriv f) t) = c⁻¹ • (∫ t, kernel t • f t) - f 0 := by
  have test {g : ℝ → ℂ} (hc : Continuous g) (hk : HasCompactSupport g) : Test g := by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
    exact ⟨hc,B,fun t => (hB t).trans (le_mul_of_one_le_left
      ((norm_nonneg _).trans (hB t)) (Real.one_le_exp_iff.mpr (abs_nonneg _)))⟩
  have hg : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  exact distribution (test hf.continuous hs) (test hg.continuous hs.deriv)
    (test (hg.continuous_deriv (by simp)) hs.deriv.deriv)
    (fun t => (hf.differentiable (by simp) t).hasDerivAt)
    (fun t => (hg.differentiable (by simp) t).hasDerivAt)

abbrev Space := Y Theta.K

theorem test_U (y : Space) : Test (fun t => U Theta.K t y) :=
  ⟨continuous_U _ _,‖y‖,fun t => (U Theta.K t).le_of_opNorm_le (norm_U _ _) y⟩

theorem orbit_inverse (y : Space) (t : ℝ) :
    HasDerivAt (fun u => U Theta.K u (inverseG y)) (Complex.I • U Theta.K t y) t :=
  ((G_eq_iff _).mp (G_inverseG y)).orbit t

theorem orbit_second (y : Space) (t : ℝ) :
    HasDerivAt (fun u => Complex.I • U Theta.K u (inverseG y)) (-(U Theta.K t y)) t := by
  simpa only [smul_smul,Complex.I_mul_I,neg_one_smul] using
    (orbit_inverse y t).fun_const_smul Complex.I

theorem orbit_distribution (y : Space) :
    (∫ t, v t • U Theta.K t y) = inverseSquare y -
      c⁻¹ • (∫ t, kernel t • U Theta.K t (inverseSquare y)) := by
  have hi : Test (fun t => Complex.I • U Theta.K t (inverseG y)) := by
    obtain ⟨hc,B,hB⟩ := test_U (inverseG y)
    exact ⟨hc.const_smul Complex.I,B,fun t => by rw [norm_smul,Complex.norm_I,one_mul]; exact hB t⟩
  have hn : Test (fun t => -(U Theta.K t y)) := by
    obtain ⟨hc,B,hB⟩ := test_U y
    exact ⟨hc.neg,B,fun t => by rw [norm_neg]; exact hB t⟩
  rw [inverseSquare_eq]
  have h := distribution (test_U (inverseG (inverseG y))) hi hn
    (orbit_inverse (inverseG y)) (orbit_second y)
  simp only [smul_neg,integral_neg,U_zero] at h
  exact neg_eq_iff_eq_neg.mp h |>.trans (neg_sub _ _)

private theorem quotient_integral {a : ℝ → ℝ} (ha : Weighted.Kernel (fun t => (a t : ℂ)))
    (g : X) :
    (∫ t, a t • U Theta.K t (q Theta.K g)) = q Theta.K (ha.conv g) := by
  change _ = q Theta.K (∫ t, (a t : ℂ) • τ t g)
  rw [← (q Theta.K).integral_comp_comm (ha.integrable g)]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [map_smul,U_q]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

theorem kernel_orbit_zero (y : Space) :
    (∫ t, kernel t • U Theta.K t y) = 0 := by
  obtain ⟨g,rfl⟩ := q_surj _ y
  rw [quotient_integral Weighted.theta]
  exact Weighted.kernel_zero g

theorem v_orbit (y : Space) : (∫ t, v t • U Theta.K t y) = inverseSquare y := by
  rw [orbit_distribution,kernel_orbit_zero,smul_zero,sub_zero]

theorem q_conv (g : X) : q Theta.K (weighted_v.conv g) = inverseSquare (q Theta.K g) :=
  (quotient_integral (a := v) weighted_v g).symm.trans (v_orbit _)

/-- The original square domain and equation hold for every input in X. -/
theorem G2_q_conv (g : X) :
    ∃ x : squareDomain Theta.K, x.val.val = q Theta.K (weighted_v.conv g) ∧
      G2 Theta.K x = q Theta.K g := by
  refine ⟨squareLift (q Theta.K g),?_,G2_squareLift _⟩
  rw [q_conv,inverseSquare_eq]
  rfl

theorem quotient_eq : weighted_v.quotient Theta.K = inverseSquare := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨g,rfl⟩ := q_surj _ y
  exact q_conv g

theorem preserves_even (y : evenPart Theta.reflect_K) :
    weighted_v.quotient Theta.K y.val ∈ evenPart Theta.reflect_K := by
  rw [quotient_eq]
  exact (evenInverseSquare y).property

def A : evenPart Theta.reflect_K →L[ℂ] evenPart Theta.reflect_K :=
  ((weighted_v.quotient Theta.K).comp (evenPart Theta.reflect_K).subtypeL).codRestrict _
    preserves_even

theorem A_eq : A = evenInverseSquare := by
  apply ContinuousLinearMap.ext
  intro y
  exact Subtype.ext (congrArg (fun L : Space →L[ℂ] Space => L y.val) quotient_eq)

#check v_pos
#print axioms v_pos
#check distribution_smooth
#print axioms distribution_smooth
#check test_U
#print axioms test_U
#check orbit_inverse
#print axioms orbit_inverse
#check orbit_second
#print axioms orbit_second
#check orbit_distribution
#print axioms orbit_distribution
#check kernel_orbit_zero
#print axioms kernel_orbit_zero
#check v_orbit
#print axioms v_orbit
#check q_conv
#print axioms q_conv
#check G2_q_conv
#print axioms G2_q_conv
#check quotient_eq
#print axioms quotient_eq
#check preserves_even
#print axioms preserves_even
#check A
#print axioms A
#check A_eq
#print axioms A_eq

end HilbertPolya.Spectral.Translation.OperatorKernelInv
