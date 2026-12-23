import Spectral.OperatorPoisson
import Spectral.OperatorEdge

/-! Approach to the two strip ends on the line of imaginary part −3/4,
paper/quotient.tex §2.3. -/

set_option autoImplicit false
noncomputable section
open scoped Real

namespace HilbertPolya.Spectral.Translation.Radial
open OperatorEdge

private theorem cayley_plus (z : ℂ) (hz : |z.im| < 1) :
    herglotzRieszKernel 0 (stripB z) 1 = Complex.exp (↑(π / 2 : ℝ) * z) := by
  have hc := strip_cosh_ne_zero z hz
  rw [herglotzRieszKernel_def, sub_zero, sub_zero, stripB, Complex.tanh_eq_sinh_div_cosh,
    one_add_div hc, one_sub_div hc, div_div_div_cancel_right₀ hc, Complex.cosh_add_sinh,
    Complex.cosh_sub_sinh, Complex.exp_neg, div_inv_eq_mul, ← Complex.exp_add]
  congr 1
  unfold stripD
  push_cast
  ring

private theorem cayley_minus (z : ℂ) (hz : |z.im| < 1) :
    herglotzRieszKernel 0 (stripB z) (-1) = Complex.exp (-(↑(π / 2 : ℝ) * z)) := by
  rw [Complex.exp_neg, ← cayley_plus z hz]
  simp only [herglotzRieszKernel_def, sub_zero, inv_div]
  rw [show -1 + stripB z = -(1 - stripB z) by ring,
    show -1 - stripB z = -(1 + stripB z) by ring, neg_div_neg_eq]

private theorem eval_factor {η w : ℂ} (hη : ‖η‖ = 1) (hw : ‖w‖ < 1)
    {d E : ℝ} (hd : 0 < d) (hE : 1 ≤ E)
    (hp : poissonKernel 0 w η = d * E) (hn : ‖herglotzRieszKernel 0 w η‖ = E) :
    1 / Real.sqrt (1 - ‖w‖^2) ≤ 1 / Real.sqrt d * E := by
  have h : 0 < ‖η - w‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_apply_ne norm (hη.trans_ne hw.ne')))
  rw [herglotzRieszKernel_def, sub_zero, sub_zero, norm_div, div_eq_iff h.ne'] at hn
  have hdist : 1 ≤ E * ‖η - w‖ := by
    have ht := norm_add_le (η+w) (η-w)
    rw [show η+w+(η-w) = η+η by ring, ← two_smul ℝ η, norm_smul, hη, hn] at ht
    norm_num at ht
    linarith [le_mul_of_one_le_left h.le hE]
  rw [poissonKernel_def, sub_zero, sub_zero, hη, one_pow,
    div_eq_iff (pow_ne_zero 2 h.ne')] at hp
  have he : 0 < E := zero_lt_one.trans_le hE
  have hg : 0 < 1 - ‖w‖^2 := by rw [hp]; positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (Real.sqrt_pos.mpr hg)
    (Real.sqrt_pos.mpr hd), one_mul]
  have hl : d ≤ E^2 * (1 - ‖w‖^2) := by
    rw [hp]
    calc
      d ≤ d * (E * (E * ‖η - w‖)^2) :=
        le_mul_of_one_le_right hd.le (one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ hdist))
      _ = _ := by ring
  simpa only [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq he.le] using Real.sqrt_le_sqrt hl

/-- Both exponential estimates use the same point of the arithmetic line.
The Poisson lower bound holds with equality at the chosen endpoint. -/
theorem approach (η : ℂ) (hη : η = 1 ∨ η = -1) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∃ x : ℝ, |x| = t ∧
      d * Real.exp (Real.pi / 2 * t) ≤ poissonKernel 0 (stripB (edgePoint x)) η ∧
      1 / Real.sqrt (1 - ‖stripB (edgePoint x)‖^2) ≤ C * Real.exp (Real.pi / 2 * t) := by
  let d := Real.cos (π / 2 * (3 / 4))
  have hd : 0 < d := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  refine ⟨d, 1 / Real.sqrt d, hd, by positivity, ?_⟩
  intro t ht
  let E := Real.exp (π / 2 * t)
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  have hnorm : ‖η‖ = 1 := by rcases hη with rfl | rfl <;> simp
  have hex : ∃ x : ℝ, |x| = t ∧
      poissonKernel 0 (stripB (edgePoint x)) η = d * E ∧
      ‖herglotzRieszKernel 0 (stripB (edgePoint x)) η‖ = E := by
    have hre (x : ℝ) : (↑(π / 2 : ℝ) * edgePoint x : ℂ).re = π / 2 * x := by
      norm_num [edgePoint, Complex.mul_re, Complex.sub_re, Complex.mul_I_re,
        Complex.div_ofNat_im]
    have him (x : ℝ) : (↑(π / 2 : ℝ) * edgePoint x : ℂ).im = -(π / 2 * (3 / 4)) := by
      norm_num [edgePoint, Complex.mul_im, Complex.sub_im, Complex.mul_I_im,
        Complex.div_ofNat_re]
    rcases hη with rfl | rfl
    · refine ⟨t, abs_of_nonneg ht, ?_⟩
      rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
        cayley_plus _ (edgePoint_mem t), Complex.norm_exp, Complex.exp_re, hre, him, Real.cos_neg]
      exact ⟨mul_comm _ _, rfl⟩
    · refine ⟨-t, by rw [abs_neg, abs_of_nonneg ht], ?_⟩
      rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
        cayley_minus _ (edgePoint_mem (-t)), Complex.norm_exp, Complex.exp_re, Complex.neg_re,
        Complex.neg_im, hre, him, neg_neg, mul_neg, neg_neg]
      exact ⟨mul_comm _ _, rfl⟩
  obtain ⟨x,hx,hp,hn⟩ := hex
  exact ⟨x,hx,hp.ge,eval_factor hnorm (norm_stripB_lt_one _ (edgePoint_mem x)) hd hE hp hn⟩

#check approach
#print axioms approach

end HilbertPolya.Spectral.Translation.Radial
