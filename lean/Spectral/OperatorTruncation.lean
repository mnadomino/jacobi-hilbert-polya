import Spectral.OperatorKernelInv
import Spectral.VerticalInversion
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Weighted stability of the normalized tail integral and the convolution
operators of paper/powers.tex §4, with the Euler error isolated. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open Real (exp)
open scoped Topology ENNReal

namespace HilbertPolya.Spectral.Translation.OperatorTruncation
open Weighted OperatorKernelInv

def size (f : ℝ → ℂ) : ℝ := ∫ t, ‖f t‖ * exp |t|

def mass (f : ℝ → ℂ) : ℂ := ∫ t, f t

private def ramp (x u : ℝ) := max (u-|x|) 0

private theorem ramp_nn (x u : ℝ) : 0 ≤ ramp x u := le_max_right _ _

def tail (f : ℝ → ℂ) (x : ℝ) := ∫ u, ramp x u • f u

def normalized (f : ℝ → ℂ) (x : ℝ) := (mass f)⁻¹ * tail f x

theorem tail_eq (f : ℝ → ℂ) (x : ℝ) :
    tail f x = ∫ u in Ioi |x|, (u-|x|) • f u := by
  rw [tail,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only
  by_cases hu : |x| < u
  · rw [indicator_of_mem (mem_Ioi.mpr hu),ramp,max_eq_left (sub_nonneg.mpr hu.le)]
  · rw [indicator_of_notMem (mt mem_Ioi.mp hu),ramp,max_eq_right (sub_nonpos.mpr (le_of_not_gt hu)),
      zero_smul]

theorem normalized_zero {f : ℝ → ℂ} (hf : mass f = 0) : normalized f = 0 := by
  ext x
  simp [normalized,hf]

theorem size_nonneg (f : ℝ → ℂ) : 0 ≤ size f :=
  integral_nonneg fun _ => by positivity

private def bump (t : ℝ) : ℝ := 2 * exp (-(1/2)*|t|)

private theorem bump_int : Integrable bump := by
  unfold bump
  apply Integrable.const_mul
  rw [← integrableOn_univ, ← show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi,
    integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1/2) 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  · refine (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (mem_Ioi.mp hx)]

def bound : ℝ := (∫ x, bump x) + ∫ x, bump x

private theorem ramp_le (x u : ℝ) :
    exp |x| * ramp x u ≤ (bump (x-u) + bump (-x-u)) * exp |u| := by
  have hp (t : ℝ) : 0 ≤ bump t := by unfold bump; positivity
  rcases le_total u |x| with hu|hu
  · rw [ramp, max_eq_right (sub_nonpos.mpr hu),mul_zero]
    exact mul_nonneg (add_nonneg (hp _) (hp _)) (Real.exp_pos _).le
  have h : bump (|x|-u) ≤ bump (x-u) + bump (-x-u) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (hp _)
    · rw [abs_of_nonpos hx]
      exact le_add_of_nonneg_left (hp _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [ramp,max_eq_left (sub_nonneg.mpr hu), bump, abs_of_nonpos (sub_nonpos.mpr hu),
    abs_of_nonneg ((abs_nonneg x).trans hu : 0 ≤ u),mul_assoc,← Real.exp_add]
  calc
    _ ≤ exp |x| * (2 * exp ((u-|x|)/2)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((u-|x|)/2)]) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm,← Real.exp_add]; ring_nf

variable {f g : ℝ → ℂ}

theorem plain (hf : Kernel f) : Integrable f :=
  hf.bound.mono' hf.meas (ae_of_all _ fun _ => le_mul_of_one_le_right
    (norm_nonneg _) (Real.one_le_exp_iff.mpr (abs_nonneg _)))

private theorem ramp_int (hf : Kernel f) (x : ℝ) :
    Integrable (fun u => ramp x u • f u) := by
  refine hf.bound.mono' ((show Continuous (ramp x) by unfold ramp; fun_prop).aestronglyMeasurable.smul
    hf.meas) (ae_of_all _ fun u => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ramp_nn x u),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact max_le (by linarith [Real.add_one_le_exp |u|, le_abs_self u,abs_nonneg x]) (Real.exp_pos _).le

private def F (f : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  exp |p.1| • (ramp p.1 p.2 • f p.2)

private theorem slice (f : ℝ → ℂ) (u : ℝ) :
    Integrable (fun x => F f (x,u)) ∧
    (∫ x, ‖F f (x,u)‖) ≤ bound * (‖f u‖ * exp |u|) := by
  have hi := bump_int.comp_sub_right u
  have h := (hi.add hi.comp_neg).mul_const (‖f u‖ * exp |u|)
  have hle (x : ℝ) :
      ‖F f (x,u)‖ ≤ (bump (x-u) + bump (-x-u)) * (‖f u‖ * exp |u|) := by
    simp only [F,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (ramp_nn x u)]
    rw [← mul_assoc,mul_comm ‖f u‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ramp_le _ _) (norm_nonneg _)
  have hi' : Integrable (fun x => F f (x,u)) :=
    h.mono' (Continuous.aestronglyMeasurable (by simp only [F,ramp]; fun_prop)) (ae_of_all _ hle)
  refine ⟨hi', (integral_mono hi'.norm h hle).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_mul_const, integral_add hi hi.comp_neg, integral_neg_eq_self (fun x => bump (x-u)),
    integral_sub_right_eq_self]
  rfl

private theorem raw_meas (hf : Kernel f) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => ramp p.1 p.2 • f p.2)
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (volume.prod volume) :=
    hf.meas.aemeasurable.comp_snd.aestronglyMeasurable
  exact (show Continuous (fun p : ℝ × ℝ => ramp p.1 p.2) by unfold ramp; fun_prop).aestronglyMeasurable.smul hm

private theorem F_int (hf : Kernel f) : Integrable (F f) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (F f) (volume.prod volume) :=
    (show Continuous (fun p : ℝ × ℝ => exp |p.1|) by fun_prop).aestronglyMeasurable.smul (raw_meas hf)
  refine (integrable_prod_iff' hm).mpr ⟨ae_of_all _ fun u => (slice f u).1,?_⟩
  refine (hf.bound.const_mul bound).mono' hm.norm.prod_swap.integral_prod_right' (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (slice f u).2

private theorem F_eq (f : ℝ → ℂ) (x : ℝ) :
    ‖∫ u, F f (x,u)‖ = ‖tail f x‖ * exp |x| := by
  simp only [F,tail,integral_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm]

theorem tail_kernel (hf : Kernel f) : Kernel (tail f) := by
  refine ⟨(raw_meas hf).integral_prod_right',?_⟩
  simpa only [F_eq] using (F_int hf).integral_prod_left.norm

theorem size_tail (hf : Kernel f) : size (tail f) ≤ bound * size f := by
  unfold size
  rw [← integral_const_mul]
  have h := (F_int hf).norm
  refine le_trans (integral_mono (tail_kernel hf).bound h.integral_prod_left
    (fun x => (F_eq f x).symm.le.trans (norm_integral_le_integral_norm _))) ?_
  rw [integral_integral_swap (f := fun x u => ‖F f (x,u)‖) h]
  exact integral_mono h.integral_prod_right (hf.bound.const_mul bound) (fun u => (slice f u).2)

#check size
#print axioms size
#check mass
#print axioms mass
#check tail
#print axioms tail
#check normalized
#print axioms normalized
#check tail_eq
#print axioms tail_eq
#check normalized_zero
#print axioms normalized_zero
#check size_nonneg
#print axioms size_nonneg
#check plain
#print axioms plain
#check tail_kernel
#print axioms tail_kernel
#check size_tail
#print axioms size_tail

theorem kernel_sub (hf : Kernel f) (hg : Kernel g) : Kernel (f-g) := by
  have hm := hf.meas.sub hg.meas
  refine ⟨hm,(hf.bound.add hg.bound).mono' (hm.norm.mul continuous_abs.rexp.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖(f-g) t‖ * exp |t|),
    Pi.sub_apply, Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le

theorem normalized_kernel (hf : Kernel f) : Kernel (normalized f) := by
  have ht := tail_kernel hf
  refine ⟨aestronglyMeasurable_const.mul ht.meas, ?_⟩
  simpa only [normalized, norm_mul, mul_assoc] using ht.bound.const_mul ‖(mass f)⁻¹‖

theorem mass_le (hf : Kernel f) (hg : Kernel g) : ‖mass f - mass g‖ ≤ size (f-g) := by
  rw [mass,mass,← integral_sub (plain hf) (plain hg)]
  exact norm_integral_le_of_norm_le (kernel_sub hf hg).bound (ae_of_all _ fun _ =>
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (abs_nonneg _)))

theorem tail_sub (hf : Kernel f) (hg : Kernel g) : tail (f-g) = tail f - tail g := by
  funext x
  simp only [tail,Pi.sub_apply,smul_sub,integral_sub (ramp_int hf x) (ramp_int hg x)]

theorem size_normalized_sub (hf : Kernel f) (hg : Kernel g) :
    size (normalized f - normalized g) ≤
      ‖(mass f)⁻¹‖ * (bound * size (f-g)) +
      ‖(mass f)⁻¹ - (mass g)⁻¹‖ * size (tail g) := by
  have ht := tail_kernel (kernel_sub hf hg)
  have hi := ht.bound.const_mul ‖(mass f)⁻¹‖
  have hj := (tail_kernel hg).bound.const_mul ‖(mass f)⁻¹ - (mass g)⁻¹‖
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (size_tail (kernel_sub hf hg)) (norm_nonneg _)) le_rfl)
  unfold size
  rw [← integral_const_mul,← integral_const_mul,← integral_add hi hj]
  apply integral_mono (kernel_sub (normalized_kernel hf) (normalized_kernel hg)).bound (hi.add hj)
  intro x
  simp only [Pi.add_apply,Pi.sub_apply,normalized,tail_sub hf hg]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← norm_mul, ← norm_mul]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  ring

theorem conv_sub_le (hf : Kernel f) (hg : Kernel g) :
    ‖hf.conv - hg.conv‖ ≤ size (f-g) := by
  have h : hf.conv - hg.conv = (kernel_sub hf hg).conv := by
    apply ContinuousLinearMap.ext
    intro x
    change (∫ t, f t • τ t x) - (∫ t, g t • τ t x) = ∫ t, (f t-g t) • τ t x
    simp only [sub_smul, integral_sub (hf.integrable x) (hg.integrable x)]
  rw [h]
  exact (kernel_sub hf hg).conv_norm

#check kernel_sub
#print axioms kernel_sub
#check normalized_kernel
#print axioms normalized_kernel
#check mass_le
#print axioms mass_le
#check tail_sub
#print axioms tail_sub
#check size_normalized_sub
#print axioms size_normalized_sub
#check conv_sub_le
#print axioms conv_sub_le

section Convergence

variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℂ}

theorem tendsto_mass (hF : ∀ i, Kernel (F i)) (hg : Kernel g)
    (h : Tendsto (fun i => size (F i - g)) l (𝓝 0)) :
    Tendsto (fun i => mass (F i)) l (𝓝 (mass g)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => mass_le (hF i) hg) h)

theorem eventually_nonzero (hF : ∀ i, Kernel (F i)) (hg : Kernel g)
    (h : Tendsto (fun i => size (F i - g)) l (𝓝 0)) (hn : mass g ≠ 0) :
    ∀ᶠ i in l, mass (F i) ≠ 0 :=
  (tendsto_mass hF hg h).eventually (eventually_ne_nhds hn)

theorem tendsto_normalized (hF : ∀ i, Kernel (F i)) (hg : Kernel g)
    (h : Tendsto (fun i => size (F i - g)) l (𝓝 0)) (hn : mass g ≠ 0) :
    Tendsto (fun i => size (normalized (F i) - normalized g)) l (𝓝 0) := by
  have ht := (tendsto_mass hF hg h).inv₀ hn
  have hb := (ht.norm.mul (h.const_mul bound)).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp ht).mul_const (size (tail g)))
  simp only [mul_zero,zero_mul,add_zero] at hb
  exact squeeze_zero (fun _ => size_nonneg _) (fun i => size_normalized_sub (hF i) hg) hb

theorem tendsto_conv (hF : ∀ i, Kernel (F i)) (hg : Kernel g)
    (h : Tendsto (fun i => size (F i - g)) l (𝓝 0)) :
    Tendsto (fun i => (hF i).conv) l (𝓝 hg.conv) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => conv_sub_le (hF i) hg) h)

def exactKernel (u : ℝ) : ℂ := Theta.kernel u

theorem mass_exact : mass exactKernel = (c : ℂ) := integral_complex_ofReal

theorem mass_exact_ne : mass exactKernel ≠ 0 :=
  mass_exact.trans_ne (Complex.ofReal_ne_zero.mpr c_pos.ne')

theorem normalized_exact : normalized exactKernel = vc := by
  funext x
  have h (u : ℝ) : (u-|x|) • exactKernel u = (↑((u-|x|) * Theta.kernel u) : ℂ) := by
    rw [Complex.ofReal_mul]
    exact RCLike.real_smul_eq_coe_mul _ _
  rw [normalized,mass_exact,tail_eq]
  simp only [h, integral_complex_ofReal]
  rw [vc,v_eq,Complex.ofReal_mul,Complex.ofReal_inv]

theorem truncation (hF : ∀ i, Kernel (F i))
    (h : Tendsto (fun i => size (F i - exactKernel)) l (𝓝 0)) :
    Tendsto (fun i => mass (F i)) l (𝓝 (c : ℂ)) ∧
    (∀ᶠ i in l, mass (F i) ≠ 0) ∧
    Tendsto (fun i => size (normalized (F i) - vc)) l (𝓝 0) ∧
    Tendsto (fun i => (normalized_kernel (hF i)).conv) l (𝓝 weighted_v.conv) := by
  have hk : Kernel exactKernel := Weighted.theta
  have ht := tendsto_normalized hF hk h mass_exact_ne
  rw [normalized_exact] at ht
  exact ⟨mass_exact ▸ (tendsto_mass hF hk h), eventually_nonzero hF hk h mass_exact_ne,
    ht, tendsto_conv (fun i => normalized_kernel (hF i)) weighted_v ht⟩

end Convergence

#check tendsto_mass
#print axioms tendsto_mass
#check eventually_nonzero
#print axioms eventually_nonzero
#check tendsto_normalized
#print axioms tendsto_normalized
#check tendsto_conv
#print axioms tendsto_conv
#check exactKernel
#print axioms exactKernel
#check mass_exact
#print axioms mass_exact
#check mass_exact_ne
#print axioms mass_exact_ne
#check normalized_exact
#print axioms normalized_exact
#check truncation
#print axioms truncation

/-- The error envelope in the vertical integral in §4. -/
def envelope (x : ℝ) : ℝ := exp (-(3/2)*|x|)

theorem envelope_int : Integrable (fun x => envelope x * exp |x|) := by
  convert! bump_int.const_mul (1/2 : ℝ) using 1
  funext x
  unfold envelope bump
  rw [← Real.exp_add,show -(3/2:ℝ)*|x| + |x| = -(1/2)*|x| by ring]
  ring

theorem envelope_mem : MemLp envelope 2 μ := by
  have hp (x : ℝ) : 0 < 2 * Real.cosh (2*x) := mul_pos two_pos (Real.cosh_pos _)
  have hc : Continuous envelope := by unfold envelope; fun_prop
  have hm : Measurable weight := by unfold weight; fun_prop
  apply (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable (μ := μ))).mpr
  rw [μ, integrable_withDensity_iff hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Real.norm_eq_abs, sq_abs, weight, ENNReal.toReal_ofReal (hp _).le]
  refine bump_int.mono' ((hc.pow 2).mul
    (show Continuous (fun x : ℝ => 2 * Real.cosh (2*x)) by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp x).le)]
  have h : 2 * Real.cosh (2*x) ≤ 2 * exp (2*|x|) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), two_mul (exp _)]
    exact add_le_add (Real.exp_le_exp.mpr (by linarith [le_abs_self x]))
      (Real.exp_le_exp.mpr (by linarith [neg_le_abs x]))
  refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ?_
  rw [envelope,bump,mul_left_comm,sq,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [abs_nonneg x])) two_pos.le

#check envelope
#print axioms envelope
#check envelope_int
#print axioms envelope_int
#check envelope_mem
#print axioms envelope_mem

theorem envelope_size {b : ℝ} (hm : AEStronglyMeasurable f volume)
    (he : ∀ x, ‖f x‖ ≤ b * envelope x) :
    Kernel f ∧ size f ≤ b * ∫ x, envelope x * exp |x| := by
  have h (x : ℝ) : ‖f x‖ * exp |x| ≤ b * (envelope x * exp |x|) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he x) (Real.exp_pos _).le
  have hi := envelope_int.const_mul b
  have hk : Kernel f := by
    refine ⟨hm,hi.mono' (hm.norm.mul continuous_abs.rexp.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖f x‖ * exp |x|)]
    exact h x
  rw [← integral_const_mul]
  exact ⟨hk,integral_mono hk.bound hi h⟩

theorem of_error {b : ℝ} (hm : AEStronglyMeasurable f volume)
    (he : ∀ x, ‖f x - exactKernel x‖ ≤ b * envelope x) :
    Kernel f ∧ MemLp f 2 μ := by
  have hk : Kernel exactKernel := Weighted.theta
  have herr (x : ℝ) : ‖(exactKernel - f) x‖ ≤ b * envelope x := by
    rw [Pi.sub_apply,norm_sub_rev]
    exact he x
  have ha := hk.meas.sub hm
  have hd : MemLp (exactKernel - f) 2 μ := by
    apply envelope_mem.of_le_mul (c := b) (ha.mono_ac (withDensity_absolutelyContinuous _ _))
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < envelope x from Real.exp_pos _)]
    exact herr x
  have hk' : MemLp exactKernel 2 μ := Theta.kernel_memLp
  simpa only [sub_sub_cancel] using
    And.intro (kernel_sub hk (envelope_size ha herr).1) (hk'.sub hd)

section Error

variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℂ} {B : ι → ℝ}

theorem weighted_limit (hm : ∀ i, AEStronglyMeasurable (F i) volume)
    (he : ∀ i x, ‖F i x - exactKernel x‖ ≤ B i * envelope x)
    (hb : Tendsto B l (𝓝 0)) :
    Tendsto (fun i => size (F i - exactKernel)) l (𝓝 0) := by
  have hk : Kernel exactKernel := Weighted.theta
  refine squeeze_zero (fun _ => size_nonneg _)
    (fun i => (envelope_size ((hm i).sub hk.meas) (b := B i) (he i)).2) ?_
  simpa only [zero_mul] using hb.mul_const (∫ x, envelope x * exp |x|)

theorem X_limit (hm : ∀ i, AEStronglyMeasurable (F i) volume)
    (he : ∀ i x, ‖F i x - exactKernel x‖ ≤ B i * envelope x)
    (hb : Tendsto B l (𝓝 0)) :
    Tendsto (fun i => (of_error (hm i) (he i)).2.toLp (F i)) l (𝓝 Theta.K) := by
  have ht := hb.mul_const ‖envelope_mem.toLp envelope‖
  rw [zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub ((of_error (hm i) (he i)).2.toLp (F i)) Theta.K,
    (of_error (hm i) (he i)).2.coeFn_toLp, Theta.K_ae, envelope_mem.coeFn_toLp]
    with x hs hf hk hg
  rw [hs,Pi.sub_apply,hf,hk,hg,Real.norm_eq_abs,
    abs_of_pos (show 0 < envelope x from Real.exp_pos _)]
  exact he i x

end Error

#check envelope_size
#print axioms envelope_size
#check of_error
#print axioms of_error
#check weighted_limit
#print axioms weighted_limit
#check X_limit
#print axioms X_limit

open PrimeBands
open scoped Real

/-- Product over primes strictly below N. -/
def primes (N : ℕ) (t : ℝ) : ℂ :=
  ∏ p ∈ Finset.range N with p.Prime, (1 - (p:ℂ) ^ (-line t))⁻¹

private theorem line_re (t : ℝ) : (line t).re = 2 := by simp [line]

def term (t : ℝ) : ℕ →*₀ ℂ where
  toFun n := (n : ℂ) ^ (-line t)
  map_zero' := by
    have h : line t ≠ 0 := ne_of_apply_ne Complex.re (by simp [line_re])
    simp [h]
  map_one' := by simp
  map_mul' m n := by
    simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-line t)

private theorem term_sum (t : ℝ) : Summable (term t) := by
  change Summable (fun n : ℕ => (n:ℂ) ^ (-line t))
  simpa only [one_div,Complex.cpow_neg] using
    (Complex.summable_one_div_nat_cpow.mpr (show 1 < (line t).re by rw [line_re]; norm_num))

private theorem term_zeta (t : ℝ) : ∑' n, term t n = riemannZeta (line t) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by rw [line_re]; norm_num : 1 < (line t).re),
    (term_sum t).tsum_eq_zero_add, map_zero, zero_add]
  apply tsum_congr
  intro n
  change ((↑(n+1):ℂ) ^ (-line t)) = _
  rw [Complex.cpow_neg, Nat.cast_add, Nat.cast_one,one_div]

theorem primes_smooth (N : ℕ) (t : ℝ) :
    primes N t = ∑' m : N.smoothNumbers, term t m := by
  induction N with
  | zero =>
    rw [Nat.smoothNumbers_zero, primes, Finset.range_zero, Finset.filter_empty,
      Finset.prod_empty, tsum_singleton, map_one]
  | succ n ih =>
    rw [primes, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.prod_insert (by simp), ← (Nat.equivProdNatSmoothNumbers hp).tsum_eq]
      have hs := (term_sum t).comp_injective (Nat.pow_right_injective hp.one_lt)
      have hpow : Summable (fun k : ℕ => term t n ^ k) := by simpa only [Function.comp_def,map_pow] using hs
      have he := tsum_geometric_of_norm_lt_one (summable_geometric_iff_norm_lt_one.mp hpow)
      change (1 - term t n)⁻¹ * primes n t = _
      have hm : Summable (fun m : n.smoothNumbers => term t m) := (term_sum t).subtype _
      rw [ih,← he,tsum_mul_tsum_of_summable_norm hpow.norm hm.norm]
      apply tsum_congr
      intro m
      simp only [Nat.equivProdNatSmoothNumbers_apply',map_mul,map_pow]
    · rw [Nat.smoothNumbers_succ hp]
      exact ih

theorem primes_limit (t : ℝ) :
    Tendsto (fun N => primes N t) atTop (𝓝 (riemannZeta (line t))) := by
  rw [← term_zeta t,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n,hn⟩ := summable_iff_nat_tsum_vanishing.mp (term_sum t) (Metric.ball 0 ε)
    (Metric.ball_mem_nhds 0 hε)
  refine ⟨n,fun N hN => ?_⟩
  have h := hn _ ((Nat.smoothNumbers_compl N).trans (show {m | N ≤ m} ⊆ {m | n ≤ m} from
    fun _ hm => hN.trans hm))
  rw [dist_comm,dist_eq_norm,primes_smooth,← (term_sum t).tsum_subtype_add_tsum_subtype_compl
    (N.smoothNumbers),add_sub_cancel_left,tsum_eq_tsum_sdiff_singleton _ (map_zero (term t))]
  exact mem_ball_zero_iff.mp h

def zBound : ℝ := ∑' n, ‖term 0 n‖

theorem primes_le (N : ℕ) (t : ℝ) : ‖primes N t‖ ≤ zBound := by
  rw [primes_smooth]
  refine le_trans (norm_tsum_le_tsum_norm ((term_sum t).subtype _).norm) ?_
  refine le_trans (Summable.tsum_subtype_le (fun n => ‖term t n‖) _
    (fun _ => norm_nonneg _) (term_sum t).norm) (le_of_eq ?_)
  unfold zBound
  apply tsum_congr
  intro n
  change ‖(n:ℂ) ^ (-line t)‖ = ‖(n:ℂ) ^ (-line 0)‖
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_nonneg (Nat.cast_nonneg n)
    (by simp [line_re]), Complex.norm_cpow_eq_rpow_re_of_nonneg (Nat.cast_nonneg n)
    (by simp [line_re])]
  simp only [Complex.neg_re,line_re]

#check primes
#print axioms primes
#check primes_smooth
#print axioms primes_smooth
#check primes_limit
#print axioms primes_limit
#check primes_le
#print axioms primes_le

def arch (t : ℝ) : ℂ :=
  1 / 2 * line t * (line t - 1) * (π : ℂ) ^ (-line t / 2) * Complex.Gamma (line t / 2)

private theorem gamma_le {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mem_Ioi.mp hx), Complex.sub_re,
    Complex.one_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

private theorem gamma_shift {z : ℂ} (hz : z.re = 1) :
    ‖z+1+1+1‖ * ‖z+1+1‖ * ‖z+1‖ * ‖z‖ * ‖Complex.Gamma z‖ ≤ Real.Gamma 5 := by
  have he : (z+1+1+1+1).re = 5 := by norm_num [hz]
  have h := gamma_le (s := z+1+1+1+1) (by rw [he]; norm_num)
  rw [he] at h
  have hne {w : ℂ} (hw : 0 < w.re) : w ≠ 0 := ne_of_apply_ne Complex.re (by simpa using hw.ne')
  rw [Complex.Gamma_add_one _ (hne (by norm_num [hz] : 0 < (z+1+1+1).re)),
    Complex.Gamma_add_one _ (hne (by norm_num [hz] : 0 < (z+1+1).re)),
    Complex.Gamma_add_one _ (hne (by norm_num [hz] : 0 < (z+1).re)),
    Complex.Gamma_add_one _ (hne (by norm_num [hz] : 0 < z.re))] at h
  simpa only [norm_mul,mul_assoc] using h

theorem arch_le (t : ℝ) :
    ‖arch t‖ ≤ (8 * Real.Gamma 5 * π ^ (-1 : ℝ)) * (1 + t^2)⁻¹ := by
  let z := line t / 2
  have hr : z.re = 1 := by norm_num [z,Complex.div_ofNat_re,line_re]
  have hi : z.im = t/2 := by norm_num [z,Complex.div_ofNat_im,line]
  have h1 : ‖line t - 1‖ ≤ 2 * ‖z+1‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    norm_num [hr,hi,line]
    nlinarith
  have h2 : 1 + t^2 ≤ 4 * ‖z+1+1+1‖ * ‖z+1+1‖ := by
    have hle : ‖z+1+1‖ ≤ ‖z+1+1+1‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
      norm_num [hr,hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ)≤4)) (norm_nonneg _))
    rw [mul_assoc,← sq,Complex.sq_norm,Complex.normSq_apply]
    norm_num [hr,hi]
    nlinarith
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),arch,show 1 / 2 * line t = z by unfold z; ring,
    norm_mul,norm_mul,norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    show (-line t / 2).re = -1 by norm_num [Complex.div_ofNat_re,line_re]]
  calc
    _ ≤ ‖z‖ * (2 * ‖z+1‖) * π ^ (-1 : ℝ) * ‖Complex.Gamma z‖ *
        (4 * ‖z+1+1+1‖ * ‖z+1+1‖) := by gcongr
    _ = 8 * (‖z+1+1+1‖ * ‖z+1+1‖ * ‖z+1‖ * ‖z‖ * ‖Complex.Gamma z‖) * π ^ (-1 : ℝ) := by ring
    _ ≤ _ := by gcongr; exact gamma_shift hr

#check arch
#print axioms arch
#check arch_le
#print axioms arch_le

private theorem line_cont : Continuous line := by unfold line; fun_prop

private theorem arch_cont : Continuous arch := by
  have hh : Continuous (fun t : ℝ => Complex.Gamma (line t / 2)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hn (n : ℕ) : line t / 2 ≠ -(n:ℂ) := by
      apply ne_of_apply_ne Complex.re
      norm_num [Complex.div_ofNat_re,line_re]
      linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact (Complex.differentiableAt_Gamma _ hn).continuousAt.comp (f := fun u : ℝ => line u / 2)
      (line_cont.div_const 2).continuousAt
  have hp : Continuous (fun t : ℝ => (π:ℂ) ^ (-line t / 2)) :=
    (line_cont.neg.div_const 2).const_cpow (.inl (by exact_mod_cast Real.pi_ne_zero))
  exact (((continuous_const.mul line_cont).mul (line_cont.sub continuous_const)).mul hp).mul hh

private theorem primes_meas (N : ℕ) : Measurable (primes N) := by
  unfold primes
  apply Finset.measurable_fun_prod
  intro p hp
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  exact (measurable_const.sub (line_cont.neg.const_cpow (.inl hn)).measurable).inv

/-- Zero extension of the vertical integrand, before inserting the phase. -/
def cut (L : ℝ) : ℝ → ℂ :=
  (Icc (-L) L).indicator (fun t => arch t * primes (⌊L⌋₊ + 1) t)

def full (t : ℝ) : ℂ := Arithmetic.xi (line t)

theorem cut_limit (t : ℝ) : Tendsto (fun L => cut L t) atTop (𝓝 (full t)) := by
  have hn : Tendsto (fun L : ℝ => ⌊L⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hp : 0 < (line t).re := by rw [line_re]; norm_num
  have h1 : line t ≠ 1 := ne_of_apply_ne Complex.re (by norm_num [line_re])
  rw [full,Arithmetic.xi_eq_zeta hp h1]
  refine (((primes_limit t).comp hn).const_mul (arch t)).congr' ?_
  filter_upwards [eventually_ge_atTop |t|] with L hL
  rw [cut,indicator_of_mem (show t ∈ Icc (-L) L from abs_le.mp hL)]
  rfl

private theorem cut_meas (L : ℝ) : Measurable (cut L) :=
  (arch_cont.measurable.mul (primes_meas _)).indicator measurableSet_Icc

private theorem full_meas : Measurable full :=
  (Arithmetic.differentiable_xi.continuous.comp line_cont).measurable

private def major (t : ℝ) := ‖arch t‖ * zBound

private theorem major_int : Integrable major := by
  have hi := integrable_inv_one_add_sq.const_mul (8 * Real.Gamma 5 * π ^ (-1 : ℝ))
  exact (hi.mono' arch_cont.aestronglyMeasurable (ae_of_all _ arch_le)).norm.mul_const zBound

private theorem cut_le (L t : ℝ) : ‖cut L t‖ ≤ major t := by
  unfold cut major
  by_cases ht : t ∈ Icc (-L) L
  · rw [indicator_of_mem ht,norm_mul]
    exact mul_le_mul_of_nonneg_left (primes_le _ _) (norm_nonneg _)
  rw [indicator_of_notMem ht,norm_zero]
  exact mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)

private theorem full_le (t : ℝ) : ‖full t‖ ≤ major t :=
  le_of_tendsto (cut_limit t).norm (Eventually.of_forall fun L => cut_le L t)

theorem full_int : Integrable full :=
  major_int.mono' full_meas.aestronglyMeasurable (ae_of_all _ full_le)

theorem cut_int (L : ℝ) : Integrable (cut L) :=
  major_int.mono' (cut_meas L).aestronglyMeasurable (ae_of_all _ (cut_le L))

theorem vertical_limit :
    Tendsto (fun L => ∫ t, ‖cut L t - full t‖) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := atTop) (F := fun L t => ‖cut L t - full t‖) (f := fun _ => (0:ℝ))
    (major + major)
    (Eventually.of_forall fun L => ((cut_meas L).sub full_meas).norm.aestronglyMeasurable)
    (Eventually.of_forall fun L => ae_of_all _ fun t => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (cut_le L t) (full_le t)))
    (major_int.add major_int)
    (ae_of_all _ fun t => tendsto_iff_norm_sub_tendsto_zero.mp (cut_limit t))
  simpa only [integral_zero] using h

#check cut
#print axioms cut
#check full
#print axioms full
#check cut_limit
#print axioms cut_limit
#check full_int
#print axioms full_int
#check cut_int
#print axioms cut_int
#check vertical_limit
#print axioms vertical_limit

def fromLine (a : ℝ → ℂ) (x : ℝ) : ℂ :=
  envelope x * lineIntegral (fun t => a t * wave |x| t)

theorem inversion : fromLine full = exactKernel := by
  let g (x : ℝ) : ℂ := Theta.kernel x * Complex.exp ((3/2:ℂ)*x)
  have hc : Continuous g :=
    (Complex.continuous_ofReal.comp Theta.continuous_kernel).mul (by fun_prop)
  have h : (fun t : ℝ => ∫ x : ℝ, g x * Complex.exp ((t:ℂ)*Complex.I*x)) = full := by
    funext t
    rw [full,← Theta.integral_K_eq_xi (by norm_num [line_re] : 1 < (line t).re)]
    apply integral_congr_ae
    filter_upwards [Theta.K_volume] with x hx
    unfold g
    rw [hx,mul_assoc,← Complex.exp_add]
    unfold line
    ring_nf
  funext x
  have hF : Integrable (fun t : ℝ => ∫ y : ℝ, g y * Complex.exp ((t:ℂ)*Complex.I*y)) :=
    h.symm ▸ full_int
  have e := angular_invert g hc (Theta.integrable_kernel_mul_exp _) hF |x|
  rw [fromLine,← h,e]
  have ha : Theta.kernel |x| = Theta.kernel x := by simp only [Theta.kernel,abs_abs]
  unfold g envelope exactKernel
  rw [ha,Complex.ofReal_exp,mul_left_comm,← Complex.exp_add]
  push_cast
  rw [show -(3/2:ℂ)*↑|x| + 3/2*↑|x| = 0 by ring,Complex.exp_zero,mul_one]

def KL (L : ℝ) : ℝ → ℂ := fromLine (cut L)

theorem KL_eq (L x : ℝ) :
    KL L x = (envelope x : ℂ) / (2*π) *
      ∫ t in Icc (-L) L, arch t * primes (⌊L⌋₊ + 1) t * wave |x| t := by
  rw [KL,fromLine,lineIntegral,← integral_indicator measurableSet_Icc]
  rw [show (fun t => cut L t * wave |x| t) = (Icc (-L) L).indicator
    (fun t => arch t * primes (⌊L⌋₊ + 1) t * wave |x| t) by
      funext t
      by_cases ht : t ∈ Icc (-L) L <;> simp [cut,ht]]
  ring

theorem KL_neg (L x : ℝ) : KL L (-x) = KL L x := by
  simp only [KL,fromLine,envelope,abs_neg]

private theorem KL_meas (L : ℝ) : AEStronglyMeasurable (KL L) volume := by
  have h : AEStronglyMeasurable (fun p : ℝ × ℝ => cut L p.2 * wave |p.1| p.2)
      (volume.prod volume) :=
    ((cut_meas L).comp measurable_snd).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by unfold wave; fun_prop))
  have hc : Continuous (fun x => (envelope x : ℂ)) := by unfold envelope; fun_prop
  exact hc.aestronglyMeasurable.mul
    (h.integral_prod_right'.aemeasurable.div
      (aemeasurable_const (b := 2 * (π:ℂ)))).aestronglyMeasurable

private theorem wave_norm (x t : ℝ) : ‖wave x t‖ = 1 := by
  simp [wave,Complex.norm_exp,Complex.mul_re]

private theorem wave_int (h : Integrable f) (x : ℝ) :
    Integrable (fun t => f t * wave x t) :=
  h.mono (h.aestronglyMeasurable.mul
    (Continuous.aestronglyMeasurable (by unfold wave; fun_prop)))
    (ae_of_all _ fun t => by rw [norm_mul,wave_norm,mul_one])

def error (L : ℝ) : ℝ := (∫ t, ‖cut L t - full t‖) / (2*π)

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  unfold error
  simpa only [zero_div] using vertical_limit.div_const (2*π)

theorem KL_error (L x : ℝ) : ‖KL L x - exactKernel x‖ ≤ error L * envelope x := by
  rw [← inversion,KL,fromLine,fromLine,← mul_sub,lineIntegral,lineIntegral,← sub_div,
    ← integral_sub (wave_int (cut_int L) _) (wave_int full_int _), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < envelope x from Real.exp_pos _),
    mul_comm, norm_div, norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,error]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [← sub_mul,norm_mul,wave_norm,mul_one]

#check fromLine
#print axioms fromLine
#check inversion
#print axioms inversion
#check KL
#print axioms KL
#check KL_eq
#print axioms KL_eq
#check KL_neg
#print axioms KL_neg
#check error_limit
#print axioms error_limit
#check KL_error
#print axioms KL_error

theorem KL_kernel (L : ℝ) : Kernel (KL L) :=
  (of_error (KL_meas L) (KL_error L)).1

theorem KL_mem (L : ℝ) : MemLp (KL L) 2 μ :=
  (of_error (KL_meas L) (KL_error L)).2

def KL_vector (L : ℝ) : X := (KL_mem L).toLp _

theorem KL_ae (L : ℝ) : KL_vector L =ᵐ[μ] KL L := (KL_mem L).coeFn_toLp

theorem KL_reflect (L : ℝ) : reflect (KL_vector L) = KL_vector L := by
  apply Lp.ext
  refine (reflect_ae _).trans (EventuallyEq.trans ?_ (KL_ae L).symm)
  have hv : KL_vector L =ᵐ[volume] KL L := (KL_ae L).filter_mono (ae_mono volume_le_μ)
  have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [(withDensity_absolutelyContinuous volume weight).ae_le (hm.ae_eq_comp hv)]
    with x hx
  exact hx.trans (KL_neg L x)

theorem KL_X : Tendsto KL_vector atTop (𝓝 Theta.K) :=
  X_limit KL_meas KL_error error_limit

theorem KL_weighted : Tendsto (fun L => size (KL L - exactKernel)) atTop (𝓝 0) :=
  weighted_limit KL_meas KL_error error_limit

def cL (L : ℝ) : ℂ := mass (KL L)

def vL (L : ℝ) : ℝ → ℂ := normalized (KL L)

theorem vL_eq (L x : ℝ) :
    vL L x = (cL L)⁻¹ * ∫ u in Ioi |x|, (u-|x|) • KL L u := by
  rw [vL,normalized,tail_eq,cL]

theorem vL_zero {L : ℝ} (h : cL L = 0) : vL L = 0 := normalized_zero h

theorem vL_neg (L x : ℝ) : vL L (-x) = vL L x := by
  simp only [vL_eq,abs_neg]

theorem vL_kernel (L : ℝ) : Kernel (vL L) := normalized_kernel (KL_kernel L)

theorem cL_limit : Tendsto cL atTop (𝓝 (c : ℂ)) :=
  (truncation KL_kernel KL_weighted).1

theorem cL_nonzero : ∀ᶠ L in atTop, cL L ≠ 0 :=
  (truncation KL_kernel KL_weighted).2.1

theorem vL_limit : Tendsto (fun L => size (vL L - vc)) atTop (𝓝 0) :=
  (truncation KL_kernel KL_weighted).2.2.1

theorem vL_conv_limit : Tendsto (fun L => (vL_kernel L).conv) atTop (𝓝 weighted_v.conv) :=
  (truncation KL_kernel KL_weighted).2.2.2

theorem vL_commute (L : ℝ) (g : X) :
    reflect ((vL_kernel L).conv g) = (vL_kernel L).conv (reflect g) := by
  change reflect (∫ t, vL L t • τ t g) = ∫ t, vL L t • τ t (reflect g)
  rw [← reflect.integral_comp_comm ((vL_kernel L).integrable g),
    ← integral_neg_eq_self (fun t => vL L t • τ t (reflect g))]
  simp only [map_smul,reflect_translate,vL_neg]

#check KL_kernel
#print axioms KL_kernel
#check KL_mem
#print axioms KL_mem
#check KL_vector
#print axioms KL_vector
#check KL_ae
#print axioms KL_ae
#check KL_reflect
#print axioms KL_reflect
#check KL_X
#print axioms KL_X
#check KL_weighted
#print axioms KL_weighted
#check cL
#print axioms cL
#check vL
#print axioms vL
#check vL_eq
#print axioms vL_eq
#check vL_zero
#print axioms vL_zero
#check vL_neg
#print axioms vL_neg
#check vL_kernel
#print axioms vL_kernel
#check cL_limit
#print axioms cL_limit
#check cL_nonzero
#print axioms cL_nonzero
#check vL_limit
#print axioms vL_limit
#check vL_conv_limit
#print axioms vL_conv_limit
#check vL_commute
#print axioms vL_commute

end HilbertPolya.Spectral.Translation.OperatorTruncation
