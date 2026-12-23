import Spectral.OperatorJets
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The strip kernel of paper/quotient.tex §2.3 via the unit-interval beta integral. -/

set_option autoImplicit false
noncomputable section
open Real (exp)
open MeasureTheory Set
open scoped ComplexConjugate Real

namespace HilbertPolya.Spectral.Translation

private def logistic (x : ℝ) := exp (4*x) / (1 + exp (4*x))

private theorem logistic_mem (x : ℝ) : logistic x ∈ Ioo (0 : ℝ) 1 := by
  unfold logistic
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

private theorem logistic_sub (x : ℝ) : 1 - logistic x = 1 / (1 + exp (4*x)) := by
  unfold logistic
  field_simp
  ring

private theorem logistic_log (x : ℝ) :
    Real.log (logistic x) - Real.log (1 - logistic x) = 4*x := by
  rw [logistic_sub, logistic, Real.log_div (by positivity) (by positivity),
    Real.log_div one_ne_zero (by positivity), Real.log_exp, Real.log_one]
  ring

private theorem logistic_image : logistic '' univ = Ioo (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨x, _, rfl⟩
    exact logistic_mem x
  · rintro ⟨h0,h1⟩
    have hp := sub_pos.mpr h1
    refine ⟨Real.log (t / (1-t)) / 4, mem_univ _, ?_⟩
    rw [logistic, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      Real.exp_log (div_pos h0 hp)]
    rw [div_eq_iff (by positivity)]
    field_simp
    ring

private theorem logistic_inj : InjOn logistic univ := by
  intro x _ y _ h
  have he := logistic_log x
  rw [h, logistic_log] at he
  linarith

private theorem logistic_deriv (x : ℝ) :
    HasDerivAt logistic (4 * logistic x * (1 - logistic x)) x := by
  have he := ((hasDerivAt_id' x).const_mul 4).exp
  convert he.div (he.const_add 1) (by positivity) using 1
  · rfl
  rw [logistic_sub, logistic]
  field_simp
  ring

private theorem beta_product (x : ℝ) (s : ℂ) :
    (logistic x : ℂ) ^ (s - 1) * (1 - (logistic x : ℂ)) ^ (1 - s - 1) =
      Complex.exp (4*x*s) / logistic x := by
  obtain ⟨hp,hl⟩ := logistic_mem x
  have hq := sub_pos.mpr hl
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have hh := congrArg Complex.ofReal (logistic_log x)
  push_cast at hh
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.cpow_def_of_ne_zero hn, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log hp.le, ← Complex.ofReal_log hq.le]
  rw [show (Real.log (logistic x) : ℂ) * (s - ↑(1:ℝ)) +
      ↑(Real.log (1 - logistic x)) * (↑(1:ℝ) - s - ↑(1:ℝ)) =
      4*x*s - ↑(Real.log (logistic x)) by rw [← hh]; push_cast; ring,
    Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hp]


private theorem logistic_cosh (x : ℝ) :
    1 - logistic x = 1 / (exp (2*x) * (2 * Real.cosh (2*x))) := by
  rw [logistic_sub, Real.cosh_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_add, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    show 2*x + 2*x = 4*x by ring, add_comm (exp _)]

private def betaArg (v : ℂ) := (2 + Complex.I * v) / 4

private theorem beta_point (x : ℝ) (v : ℂ) :
    |4 * logistic x * (1 - logistic x)| •
      ((logistic x : ℂ) ^ (betaArg v - 1) *
       (1 - (logistic x : ℂ)) ^ (1 - betaArg v - 1)) =
      4 * (Complex.exp (Complex.I*v*x) / (↑(2 * Real.cosh (2*x)) : ℂ)) := by
  obtain ⟨hp,hl⟩ := logistic_mem x
  have h0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have he := Complex.ofReal_ne_zero.mpr (Real.exp_pos (2*x)).ne'
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2*x)).ne'
  rw [abs_of_pos (mul_pos (mul_pos (by norm_num) hp) (sub_pos.mpr hl)),
    beta_product, Complex.real_smul, logistic_cosh,
    show 4*(x : ℂ)*betaArg v = ↑(2*x : ℝ) + Complex.I*v*x by
      unfold betaArg
      push_cast
      ring, Complex.exp_add, ← Complex.ofReal_exp]
  push_cast
  field_simp

private theorem beta_transform (v : ℂ) :
    Complex.betaIntegral (betaArg v) (1 - betaArg v) =
      4 * ∫ x : ℝ, Complex.exp (Complex.I*v*x) / (↑(2 * Real.cosh (2*x)) : ℂ) := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← logistic_image,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (logistic_deriv x).hasDerivWithinAt) logistic_inj,
    setIntegral_univ, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => beta_point x v)

private theorem beta_eval (v : ℂ) (hv : |v.im| < 2) :
    Complex.betaIntegral (betaArg v) (1 - betaArg v) =
      (π : ℂ) / Complex.cosh ((π : ℂ) / 4 * v) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hv
  have h : (betaArg v).re = (2 - v.im) / 4 := by
    simp [betaArg, Complex.mul_re]
    ring
  have hs : 0 < (betaArg v).re := by linarith
  have ht : 0 < (1 - betaArg v).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have he := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub,
    show (π : ℂ) * betaArg v = ((π : ℂ) / 4 * v) * Complex.I + (π : ℂ) / 2 by
      unfold betaArg
      ring, Complex.sin_add_pi_div_two, Complex.cos_mul_I] at he
  exact he.symm

/-- The full Fourier integral, with twice the width of the evaluation strip. -/
theorem integral_sech (v : ℂ) (hv : |v.im| < 2) :
    (∫ x : ℝ, Complex.exp (Complex.I*v*x) / (↑(2 * Real.cosh (2*x)) : ℂ)) =
      ((π : ℂ) / 4) / Complex.cosh ((π : ℂ) / 4 * v) := by
  have he := (beta_transform v).symm.trans (beta_eval v hv)
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [he, ← mul_div_assoc, mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)]

def stripD : ℝ := π / 4
def stripB (z : ℂ) : ℂ := Complex.tanh (stripD * z)
def stripP (z : ℂ) : ℂ := Real.sqrt stripD / Complex.cosh (stripD * z)

private theorem strip_diff {z u : ℂ} (hz : |z.im| < 1) (hu : |u.im| < 1) :
    |(z - conj u).im| < 2 := by
  rw [Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem jetVector_inner_sech (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    inner ℂ (jetVector 0 z hz) (jetVector 0 u hu) =
      (stripD : ℂ) / Complex.cosh (stripD * (z - conj u)) := by
  rw [jetVector_inner, integral_sech _ (strip_diff hz hu), stripD]
  push_cast
  rfl

private theorem strip_gap (z : ℂ) (hz : |z.im| < 1) :
    ‖Complex.sinh (stripD * z)‖ < ‖Complex.cosh (stripD * z)‖ := by
  have hp := Real.pi_pos
  obtain ⟨hl,hr⟩ := abs_lt.mp hz
  have hc := Real.cos_pos_of_mem_Ioo (x := 2*stripD*z.im) (by
    unfold stripD
    constructor <;> nlinarith)
  have h (w : ℂ) : w - conj w = ↑(2*w.im) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  have he := Complex.cosh_sub (stripD*z) (conj (stripD*z))
  rw [h, Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.cosh_conj, Complex.sinh_conj,
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sub, Complex.ofReal_inj] at he
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    ← mul_assoc] at he
  nlinarith [norm_nonneg (Complex.cosh (stripD*z)), norm_nonneg (Complex.sinh (stripD*z))]

theorem strip_cosh_ne_zero (z : ℂ) (hz : |z.im| < 1) :
    Complex.cosh (stripD * z) ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (strip_gap z hz))

theorem norm_stripB_lt_one (z : ℂ) (hz : |z.im| < 1) : ‖stripB z‖ < 1 := by
  rw [stripB, Complex.tanh_eq_sinh_div_cosh, norm_div,
    div_lt_one (norm_pos_iff.mpr (strip_cosh_ne_zero z hz))]
  exact strip_gap z hz

private theorem strip_product (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    ‖stripB z * conj (stripB u)‖ < 1 := by
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_stripB_lt_one u hu).le).trans_lt
    (norm_stripB_lt_one z hz)

theorem strip_disk_ne_zero (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    1 - stripB z * conj (stripB u) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have he := strip_product z u hz hu
  rw [← h, norm_one] at he
  exact (lt_irrefl _ he)

private theorem strip_factor (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    Complex.cosh (stripD * (z - conj u)) =
      Complex.cosh (stripD * z) * conj (Complex.cosh (stripD * u)) *
        (1 - stripB z * conj (stripB u)) := by
  have h := strip_cosh_ne_zero z hz
  have k := (map_ne_zero (starRingEnd ℂ)).mpr (strip_cosh_ne_zero u hu)
  rw [mul_sub, show (stripD : ℂ) * conj u = conj (stripD * u) by
      rw [map_mul, Complex.conj_ofReal],
    Complex.cosh_sub, Complex.cosh_conj, Complex.sinh_conj, stripB, stripB,
    Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh, map_div₀]
  field_simp

theorem strip_sech_disk (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    (stripD : ℂ) / Complex.cosh (stripD * (z - conj u)) =
      stripP z * conj (stripP u) / (1 - stripB z * conj (stripB u)) := by
  have hs : 0 ≤ stripD := by unfold stripD; positivity
  rw [strip_factor z u hz hu, stripP, stripP, map_div₀, Complex.conj_ofReal,
    div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hs, div_mul_eq_div_div]

theorem jetVector_inner_disk (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    inner ℂ (jetVector 0 z hz) (jetVector 0 u hu) =
      stripP z * conj (stripP u) / (1 - stripB z * conj (stripB u)) :=
  (jetVector_inner_sech z u hz hu).trans (strip_sech_disk z u hz hu)

/-- Expansion in the weighted disk monomials with normalized circle measure. -/
theorem jetVector_inner_hasSum (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    HasSum (fun n : ℕ => (stripP z * stripB z ^ n) * conj (stripP u * stripB u ^ n))
      (inner ℂ (jetVector 0 z hz) (jetVector 0 u hu)) := by
  rw [jetVector_inner_disk, div_eq_mul_inv]
  convert (hasSum_geometric_of_norm_lt_one (strip_product z u hz hu)).mul_left
    (stripP z * conj (stripP u)) using 1
  funext n
  rw [map_mul, map_pow, mul_pow]
  ring

theorem stripP_ne_zero (z : ℂ) (hz : |z.im| < 1) : stripP z ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (show 0 < stripD by unfold stripD; positivity)).ne') (strip_cosh_ne_zero z hz)

theorem strip_pair_cosh_ne_zero (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    Complex.cosh (stripD * (z - conj u)) ≠ 0 := by
  rw [strip_factor z u hz hu]
  exact mul_ne_zero (mul_ne_zero (strip_cosh_ne_zero z hz)
    ((map_ne_zero (starRingEnd ℂ)).mpr (strip_cosh_ne_zero u hu))) (strip_disk_ne_zero z u hz hu)

theorem integrable_sech (v : ℂ) (hv : |v.im| < 2) :
    Integrable (fun x : ℝ => Complex.exp (Complex.I*v*x) / (↑(2 * Real.cosh (2*x)) : ℂ)) := by
  have h : |(v / 2).im| < 1 := by
    rw [Complex.div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hc := strip_pair_cosh_ne_zero (v/2) (-(conj (v/2))) h (by
    rw [Complex.neg_im, Complex.conj_im, neg_neg]
    exact h)
  rw [map_neg, starRingEnd_self_apply, sub_neg_eq_add, add_halves, stripD] at hc
  push_cast at hc
  apply Integrable.of_integral_ne_zero
  rw [integral_sech v hv]
  exact div_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') (by norm_num)) hc

#check integral_sech
#print axioms integral_sech
#check stripD
#print axioms stripD
#check stripB
#print axioms stripB
#check stripP
#print axioms stripP
#check jetVector_inner_sech
#print axioms jetVector_inner_sech
#check strip_cosh_ne_zero
#print axioms strip_cosh_ne_zero
#check norm_stripB_lt_one
#print axioms norm_stripB_lt_one
#check strip_disk_ne_zero
#print axioms strip_disk_ne_zero
#check strip_sech_disk
#print axioms strip_sech_disk
#check jetVector_inner_disk
#print axioms jetVector_inner_disk
#check jetVector_inner_hasSum
#print axioms jetVector_inner_hasSum
#check stripP_ne_zero
#print axioms stripP_ne_zero
#check strip_pair_cosh_ne_zero
#print axioms strip_pair_cosh_ne_zero
#check integrable_sech
#print axioms integrable_sech

end HilbertPolya.Spectral.Translation
