import Spectral.OperatorReflection
import Spectral.OperatorMellin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The two whole-line integrations by parts for the theta kernel.
The zero mode is removed before weighting, with exponent s = w - 1/2. -/

set_option autoImplicit false
noncomputable section
open Real (exp)
open MeasureTheory Set
open scoped Real

namespace HilbertPolya.Spectral.Translation.Theta

def subTheta (x : ℝ) : ℝ := theta x - exp (x/2)

def tilt (s : ℂ) (f : ℝ → ℝ) (x : ℝ) : ℂ := (f x : ℂ) * Complex.exp (s*x)

private theorem hasDerivAt_sub (x : ℝ) :
    HasDerivAt subTheta (deriv theta x - exp (x/2) * (1/2)) x :=
  (hasDerivAt_theta x).differentiableAt.hasDerivAt.sub ((hasDerivAt_id' x).div_const 2).exp

theorem hasDerivAt_deriv_subTheta (x : ℝ) :
    HasDerivAt (deriv subTheta) (2 * kernel x + 1/4 * subTheta x) x := by
  rw [show deriv subTheta = _ from funext fun y => (hasDerivAt_sub y).deriv]
  have h := (hasDerivAt_deriv_theta x).differentiableAt.hasDerivAt.sub
    (((hasDerivAt_id' x).div_const 2).exp.mul_const (1/2))
  rw [kernel_eq_theta_all, subTheta]
  convert h using 1
  ring

private theorem v_lower_two {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 2 ≤ v n x := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hsq : 1 ≤ ((n : ℝ)+1)^2 := by nlinarith
  exact (Real.two_le_pi.trans (le_mul_of_one_le_right Real.pi_pos.le hsq)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by linarith)))

private theorem sum_le_kernel {x : ℝ} (hx : 0 ≤ x) (p : ℕ → ℝ)
    (hp : ∀ n, |p n| ≤ 2 * v n x) :
    |∑' n, p n * mode n x| ≤ kernel x := by
  have h (n : ℕ) : ‖p n * mode n x‖ ≤ pair n x := by
    have hv := v_lower_two hx n
    have hm : 0 < mode n x := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hm, ← modeDD_sub, modeDD, ← sub_mul]
    exact mul_le_mul_of_nonneg_right ((hp n).trans (by nlinarith)) hm.le
  have hs := (summable_pair hx).of_norm_bounded h
  rw [← Real.norm_eq_abs, ← (hasSum_kernel hx).tsum_eq]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum h (summable_pair hx))

theorem subTheta_bounds {x : ℝ} (hx : 0 ≤ x) :
    |subTheta x| ≤ 2 * kernel x ∧ |deriv subTheta x| ≤ 2 * kernel x := by
  have hv := v_lower_two hx
  rw [subTheta, theta_eq_modes, add_sub_cancel_left, (hasDerivAt_sub x).deriv,
    (hasDerivAt_theta x).deriv, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos two_pos]
  constructor
  · apply mul_le_mul_of_nonneg_left _ zero_le_two
    simpa only [one_mul] using sum_le_kernel hx (fun _ => 1) (fun n => by
      rw [abs_one]; linarith [hv n])
  · apply mul_le_mul_of_nonneg_left _ zero_le_two
    exact sum_le_kernel hx (fun n => 1/2 - 2 * v n x) (fun n => by
      rw [abs_le]; constructor <;> linarith [hv n])

private theorem integrable_tilt {s : ℂ} (hs : 1/2 < s.re) {f : ℝ → ℝ} (hc : Continuous f)
    (hl : ∀ x ≤ 0, |f x| ≤ 258 * exp (-x/2)) (hr : ∀ x ≥ 0, |f x| ≤ 2 * kernel x) :
    Integrable (tilt s f) := by
  have hm : Continuous (tilt s f) := by unfold tilt; fun_prop
  rw [← integrableOn_univ, ← show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi,
    integrableOn_union]
  constructor
  · refine Integrable.mono' ((integrableOn_exp_mul_Iic (sub_pos.mpr hs) 0).const_mul 258)
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [tilt, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine (mul_le_mul_of_nonneg_right (hl x hx) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, show -x/2 + s.re*x = (s.re-1/2)*x by ring]
  · refine Integrable.mono' ((integrable_kernel_mul_exp s).norm.integrableOn.const_mul 2)
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [tilt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kernel_pos x)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr x (le_of_lt hx)) (norm_nonneg _)

theorem integrable_subTheta {s : ℂ} (hs : 1/2 < s.re) : Integrable (tilt s subTheta) :=
  integrable_tilt hs (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_sub x).continuousAt)
    (fun _ hx => (subtracted_bounds hx).1) (fun _ hx => (subTheta_bounds hx).1)

theorem integrable_deriv_subTheta {s : ℂ} (hs : 1/2 < s.re) :
    Integrable (tilt s (deriv subTheta)) :=
  integrable_tilt hs
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_deriv_subTheta x).continuousAt)
    (fun _ hx => (subtracted_bounds hx).2) (fun _ hx => (subTheta_bounds hx).2)

private theorem tilt_second (s : ℂ) (x : ℝ) :
    tilt s (deriv (deriv subTheta)) x =
      2 * tilt s kernel x + (1/4) * tilt s subTheta x := by
  simp only [tilt, (hasDerivAt_deriv_subTheta x).deriv]
  push_cast
  ring

theorem integrable_deriv2_subTheta {s : ℂ} (hs : 1/2 < s.re) :
    Integrable (tilt s (deriv (deriv subTheta))) := by
  exact (((integrable_kernel_mul_exp s).const_mul 2).add
    ((integrable_subTheta hs).const_mul (1/4))).congr (ae_of_all _ fun x => (tilt_second s x).symm)

private theorem parts {f : ℝ → ℝ} {s : ℂ} (hd : Differentiable ℝ f)
    (hf : Integrable (tilt s f)) (hg : Integrable (tilt s (deriv f))) :
    (∫ x, tilt s (deriv f) x) = -s * ∫ x, tilt s f x := by
  have h (x : ℝ) : HasDerivAt (tilt s f) (tilt s (deriv f) x + s * tilt s f x) x := by
    have he : HasDerivAt (fun y : ℝ => Complex.exp (s*y)) (Complex.exp (s*x) * s) x := by
      simpa only [mul_one] using (((hasDerivAt_id' (x : ℂ)).const_mul s).cexp.comp_ofReal)
    unfold tilt
    convert ((hd x).hasDerivAt.ofReal_comp.mul he) using 1
    ring
  have he := integral_eq_zero_of_hasDerivAt_of_integrable h (hg.add (hf.const_mul s)) hf
  rw [integral_add hg (hf.const_mul s), integral_const_mul] at he
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left he

/-- Two applications on the full real line, with the positive exponential sign. -/
theorem integral_deriv2_subTheta {s : ℂ} (hs : 1/2 < s.re) :
    (∫ x, tilt s (deriv (deriv subTheta)) x) = s^2 * ∫ x, tilt s subTheta x := by
  have h₁ := parts (fun x => (hasDerivAt_sub x).differentiableAt)
    (integrable_subTheta hs) (integrable_deriv_subTheta hs)
  have h₂ := parts (fun x => (hasDerivAt_deriv_subTheta x).differentiableAt)
    (integrable_deriv_subTheta hs) (integrable_deriv2_subTheta hs)
  rw [h₂, h₁]
  ring

private theorem shifted_re {w : ℂ} (hw : 1 < w.re) : 1/2 < (w-1/2).re := by
  norm_num
  linarith

/-- The two integrations by parts in §2.1 for the actual weighted-space vector.
The transform itself integrates against Lebesgue measure. -/
theorem integral_K_parts {w : ℂ} (hw : 1 < w.re) :
    (∫ x : ℝ, K x * Complex.exp ((w-1/2)*x)) =
      w*(w-1)/2 * ∫ x, tilt (w-1/2) subTheta x := by
  let s := w-1/2
  have hs : 1/2 < s.re := shifted_re hw
  have hk : Integrable (tilt s kernel) := integrable_kernel_mul_exp s
  have h := integral_deriv2_subTheta hs
  simp_rw [tilt_second] at h
  rw [integral_add (hk.const_mul 2) ((integrable_subTheta hs).const_mul (1/4)),
    integral_const_mul, integral_const_mul] at h
  have he : (∫ x : ℝ, K x * Complex.exp ((w-1/2)*x)) = ∫ x, tilt s kernel x := by
    apply integral_congr_ae
    filter_upwards [K_volume] with x hx
    rw [hx]
    rfl
  rw [he]
  unfold s at h ⊢
  linear_combination h / 2

/-- A single positive frequency after the shift s = w - 1/2. -/
def gaussianMode (w : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (w*x - (v n x : ℂ))

private theorem gaussianMode_eq (w : ℂ) (n : ℕ) (x : ℝ) :
    gaussianMode w n x = (mode n x : ℂ) * Complex.exp ((w-1/2)*x) := by
  rw [gaussianMode, mode, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem half_series (x : ℝ) : HasSum (fun n => mode n x) (subTheta x / 2) := by
  rw [subTheta, theta_eq_modes, add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (summable_modes x).1.hasSum

private theorem gaussian_norm_series (w : ℂ) (x : ℝ) :
    HasSum (fun n => ‖gaussianMode w n x‖) ‖tilt (w-1/2) subTheta x / 2‖ := by
  have hp : 0 ≤ subTheta x / 2 :=
    (half_series x).nonneg (fun _ => (Real.exp_pos _).le)
  have he : tilt (w-1/2) subTheta x / 2 =
      ((subTheta x / 2 : ℝ) : ℂ) * Complex.exp ((w-1/2)*x) := by
    unfold tilt
    push_cast
    ring
  have hm (n : ℕ) : 0 < mode n x := Real.exp_pos _
  simp only [gaussianMode_eq, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hm _), abs_of_nonneg hp]
  exact (half_series x).mul_right _

theorem integrable_gaussianMode {w : ℂ} (hw : 1 < w.re) (n : ℕ) :
    Integrable (gaussianMode w n) := by
  refine ((integrable_subTheta (shifted_re hw)).div_const 2).mono
    (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
  · unfold gaussianMode v
    fun_prop
  have h := gaussian_norm_series w x
  rw [← h.tsum_eq]
  exact h.summable.le_tsum n (fun _ _ => norm_nonneg _)

theorem hasSum_integral_norm_gaussianMode {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n => ∫ x, ‖gaussianMode w n x‖)
      (∫ x, ‖tilt (w-1/2) subTheta x / 2‖) := by
  refine hasSum_integral_of_dominated_convergence (fun n x => ‖gaussianMode w n x‖)
    (fun n => (integrable_gaussianMode hw n).norm.aestronglyMeasurable)
    (fun n => ae_of_all _ fun x => by simp)
    (ae_of_all _ fun x => (gaussian_norm_series w x).summable) ?_
    (ae_of_all _ (gaussian_norm_series w))
  exact ((integrable_subTheta (shifted_re hw)).div_const 2).norm.congr
    (ae_of_all _ fun x => (gaussian_norm_series w x).tsum_eq.symm)

/-- The full-line exchange for h, including the two equal signs of each frequency. -/
theorem hasSum_integral_gaussianMode {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun n => ∫ x, gaussianMode w n x)
      ((∫ x, tilt (w-1/2) subTheta x) / 2) := by
  have h := hasSum_integral_of_summable_integral_norm
    (integrable_gaussianMode hw) (hasSum_integral_norm_gaussianMode hw).summable
  have he (x : ℝ) : (∑' n, gaussianMode w n x) = tilt (w-1/2) subTheta x / 2 := by
    simp_rw [gaussianMode_eq]
    rw [((Complex.hasSum_ofReal.mpr (half_series x)).mul_right _).tsum_eq, tilt]
    push_cast
    ring
  simp_rw [he] at h
  rwa [integral_div] at h

theorem integral_K_eq_gaussianSeries {w : ℂ} (hw : 1 < w.re) :
    (∫ x : ℝ, K x * Complex.exp ((w-1/2)*x)) =
      w*(w-1) * ∑' n, ∫ x, gaussianMode w n x := by
  rw [integral_K_parts hw, (hasSum_integral_gaussianMode hw).tsum_eq]
  ring

#check hasDerivAt_deriv_subTheta
#print axioms hasDerivAt_deriv_subTheta
#check subTheta_bounds
#print axioms subTheta_bounds
#check integrable_subTheta
#print axioms integrable_subTheta
#check integrable_deriv_subTheta
#print axioms integrable_deriv_subTheta
#check integrable_deriv2_subTheta
#print axioms integrable_deriv2_subTheta
#check integral_deriv2_subTheta
#print axioms integral_deriv2_subTheta
#check integral_K_parts
#print axioms integral_K_parts
#check integrable_gaussianMode
#print axioms integrable_gaussianMode
#check hasSum_integral_norm_gaussianMode
#print axioms hasSum_integral_norm_gaussianMode
#check hasSum_integral_gaussianMode
#print axioms hasSum_integral_gaussianMode
#check integral_K_eq_gaussianSeries
#print axioms integral_K_eq_gaussianSeries

end HilbertPolya.Spectral.Translation.Theta
