import Spectral.OperatorEntire

/-! Fourier jets on the open strip in paper/quotient.tex §2.3.
Pairing in X is conjugate-linear on the representing vector. The transform
and all its derivative integrals use Lebesgue measure and the positive sign. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open Real (exp)
open scoped Topology ComplexConjugate

namespace HilbertPolya.Spectral.Translation

private def rho (x : ℝ) := 2 * Real.cosh (2*x)

private theorem rho_pos (x : ℝ) : 0 < rho x := mul_pos two_pos (Real.cosh_pos _)

private theorem rho_ne (x : ℝ) : (rho x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rho_pos x).ne'

private theorem rho_lower (x : ℝ) : exp (2*|x|) ≤ rho x := by
  rw [rho, Real.cosh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem measurable_weight : Measurable weight := by unfold weight; fun_prop

private theorem weight_finite : ∀ᵐ x ∂volume, weight x < ⊤ :=
  ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private theorem weight_real (x : ℝ) : (weight x).toReal = rho x :=
  ENNReal.toReal_ofReal (rho_pos x).le

private theorem integrable_tail (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => |x|^m * exp (-b * |x|)) := by
  have hi : IntegrableOn (fun x : ℝ => |x|^m * exp (-b * |x|)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (m : ℝ)) (p := 1)
      (by have : 0 ≤ (m : ℝ) := by positivity
          linarith) zero_lt_one hb).congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, Real.rpow_one, abs_of_pos (mem_Ioi.mp hx)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_,hi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using hi

private def dualRaw (ψ : ℝ → ℂ) (x : ℝ) := conj (ψ x / (rho x : ℂ))

private theorem dual_mem {ψ : ℝ → ℂ} (hc : Continuous ψ) (n : ℕ) {a : ℝ} (ha : a < 1)
    (hψ : ∀ x, ‖ψ x‖ ≤ exp (a*|x|) * |x|^n) : MemLp (dualRaw ψ) 2 μ := by
  have hr : Continuous rho := by unfold rho; fun_prop
  have hd : Continuous (dualRaw ψ) :=
    Complex.conjCLE.continuous.comp (hc.div (Complex.continuous_ofReal.comp hr) rho_ne)
  apply (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mpr
  rw [μ, integrable_withDensity_iff measurable_weight weight_finite]
  simp only [weight_real]
  refine (integrable_tail (n*2) (show 0 < 2*(1-a) by linarith)).mono'
    (((hd.norm.pow 2).mul hr).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (rho_pos x).le),
    dualRaw, Complex.norm_conj, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (rho_pos x)]
  have hp := rho_pos x
  calc
    _ = ‖ψ x‖^2 / rho x := by field_simp
    _ ≤ (exp (a*|x|) * |x|^n)^2 / exp (2*|x|) :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hψ x) 2)
        (Real.exp_pos _) (rho_lower x)
    _ = _ := by
      rw [mul_pow, ← pow_mul, mul_comm, mul_div_assoc, sq (exp _), ← Real.exp_add,
        ← Real.exp_sub]
      ring_nf

private theorem dual_pair {ψ : ℝ → ℂ} (h : MemLp (dualRaw ψ) 2 μ) (g : X) :
    Integrable (fun x => g x * ψ x) volume ∧
    inner ℂ (h.toLp _) g = ∫ x : ℝ, g x * ψ x := by
  have he : (fun x : ℝ => (weight x).toReal • inner ℂ ((h.toLp _) x) (g x))
      =ᵐ[volume] fun x => g x * ψ x := by
    filter_upwards [(ae_withDensity_iff measurable_weight).mp h.coeFn_toLp] with x hx
    rw [weight_real, RCLike.inner_apply, hx (ENNReal.ofReal_pos.mpr (rho_pos x)).ne',
      dualRaw, starRingEnd_self_apply, Complex.real_smul]
    have hn := rho_ne x
    field_simp
  constructor
  · exact ((integrable_withDensity_iff_integrable_smul' measurable_weight weight_finite).mp
      (L2.integrable_inner (𝕜 := ℂ) (h.toLp _) g)).congr he
  · exact (integral_withDensity_eq_integral_toReal_smul measurable_weight weight_finite
      (fun x => inner ℂ ((h.toLp _) x) (g x))).trans (integral_congr_ae he)

/-- The Lebesgue transform with the positive Fourier sign. -/
def fourier (g : X) (z : ℂ) : ℂ := ∫ x : ℝ, g x * Complex.exp (Complex.I*z*x)

def jetSymbol (n : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I*z*x) * (Complex.I*x)^n

private theorem norm_jetSymbol_le (n : ℕ) {z : ℂ} {a : ℝ} (ha : |z.im| ≤ a) (x : ℝ) :
    ‖jetSymbol n z x‖ ≤ exp (a*|x|) * |x|^n := by
  have he : (Complex.I*z*x).re ≤ a*|x| := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul, one_mul, zero_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  simp only [jetSymbol, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)

private theorem jet_mem (n : ℕ) (z : ℂ) (hz : |z.im| < 1) :
    MemLp (dualRaw (jetSymbol n z)) 2 μ :=
  dual_mem (by unfold jetSymbol; fun_prop) n hz (norm_jetSymbol_le n le_rfl)

/-- The representing vector is conjugated because the second slot is linear. -/
def jetVector (n : ℕ) (z : ℂ) (hz : |z.im| < 1) : X := (jet_mem n z hz).toLp _

theorem jetVector_ae (n : ℕ) (z : ℂ) (hz : |z.im| < 1) :
    jetVector n z hz =ᵐ[μ] fun x : ℝ =>
      conj (Complex.exp (Complex.I*z*x) * (Complex.I*x)^n / (↑(2 * Real.cosh (2*x)) : ℂ)) :=
  (jet_mem n z hz).coeFn_toLp

def jet (n : ℕ) (z : ℂ) (hz : |z.im| < 1) : X →L[ℂ] ℂ :=
  innerSL ℂ (jetVector n z hz)

theorem integrable_jet (n : ℕ) (z : ℂ) (hz : |z.im| < 1) (g : X) :
    Integrable (fun x : ℝ => g x * jetSymbol n z x) :=
  (dual_pair (jet_mem n z hz) g).1

theorem jet_apply (n : ℕ) (z : ℂ) (hz : |z.im| < 1) (g : X) :
    jet n z hz g = ∫ x : ℝ, g x * (Complex.exp (Complex.I*z*x) * (Complex.I*x)^n) :=
  (dual_pair (jet_mem n z hz) g).2

private theorem majorant (n : ℕ) {a : ℝ} (ha : a < 1) (g : X) :
    Integrable (fun x : ℝ => ‖g x‖ * (exp (a*|x|) * |x|^n)) := by
  let b := fun x : ℝ => exp (a*|x|) * |x|^n
  have hb (x : ℝ) : 0 ≤ b x := by unfold b; positivity
  have hm : MemLp (dualRaw (fun x => (b x : ℂ))) 2 μ := by
    refine dual_mem (by unfold b; fun_prop) n ha fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb x)]
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _)] using
    (dual_pair hm g).1.norm

/-- Differentiation on a neighborhood inside the strip. -/
theorem hasDerivAt_jet_integral (n : ℕ) (g : X) {z : ℂ} (hz : |z.im| < 1) :
    HasDerivAt (fun w : ℂ => ∫ x : ℝ, g x * jetSymbol n w x)
      (∫ x : ℝ, g x * jetSymbol (n+1) z x) z := by
  obtain ⟨a,hza,ha⟩ := exists_between hz
  have hs : {w : ℂ | |w.im| < a} ∈ 𝓝 z :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hza
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : ℝ) => g x * jetSymbol n w x)
    (F' := fun (w : ℂ) (x : ℝ) => g x * jetSymbol (n+1) w x)
    hs ?_ (integrable_jet n z hz g)
    (integrable_jet (n+1) z hz g).aestronglyMeasurable ?_ (majorant (n+1) ha g) ?_).2
  · filter_upwards [hs] with w hw
    exact (integrable_jet n w (lt_trans hw ha) g).aestronglyMeasurable
  · refine ae_of_all _ fun x w hw => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_jetSymbol_le _ (le_of_lt hw) x) (norm_nonneg _)
  · refine ae_of_all _ fun x w _ => ?_
    have h := ((((hasDerivAt_id' w).const_mul Complex.I).mul_const (x : ℂ)).cexp).mul_const
      ((Complex.I*x)^n)
    simpa only [jetSymbol, mul_one, pow_succ', mul_assoc] using h.const_mul (g x)

theorem analyticOnNhd_fourier (g : X) :
    AnalyticOnNhd ℂ (fourier g) {z : ℂ | |z.im| < 1} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_im.abs continuous_const)
  intro z hz
  have hd := (hasDerivAt_jet_integral 0 g (z := z) hz).differentiableAt
  simp only [jetSymbol, pow_zero, mul_one] at hd
  exact hd.differentiableWithinAt

theorem iteratedDeriv_fourier (n : ℕ) (g : X) {z : ℂ} (hz : |z.im| < 1) :
    iteratedDeriv n (fourier g) z = ∫ x : ℝ, g x * jetSymbol n z x := by
  induction n generalizing z with
  | zero => simp [fourier, jetSymbol]
  | succ n ih =>
    have he : iteratedDeriv n (fourier g) =ᶠ[𝓝 z]
        fun w => ∫ x : ℝ, g x * jetSymbol n w x := by
      have hs : {w : ℂ | |w.im| < 1} ∈ 𝓝 z :=
        (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hz
      filter_upwards [hs] with w hw
      exact ih hw
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hasDerivAt_jet_integral n g hz).deriv

theorem jet_eq_iteratedDeriv (n : ℕ) (z : ℂ) (hz : |z.im| < 1) (g : X) :
    jet n z hz g = iteratedDeriv n (fourier g) z :=
  (jet_apply n z hz g).trans (iteratedDeriv_fourier n g hz).symm

theorem norm_iteratedDeriv_fourier_le (n : ℕ) (z : ℂ) (hz : |z.im| < 1) (g : X) :
    ‖iteratedDeriv n (fourier g) z‖ ≤ ‖jetVector n z hz‖ * ‖g‖ := by
  rw [← jet_eq_iteratedDeriv n z hz]
  exact norm_inner_le_norm (𝕜 := ℂ) (jetVector n z hz) g

/-- The operator norm bound is uniform even for unbounded real parts. -/
theorem jet_substrip_bound (n : ℕ) {a : ℝ} (ha : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (hz : |z.im| ≤ a), ‖jet n z (hz.trans_lt ha)‖ ≤ C := by
  let b := fun x : ℝ => exp (a*|x|) * |x|^n
  have hb (x : ℝ) : 0 ≤ b x := by unfold b; positivity
  have hm : MemLp (dualRaw (fun x => (b x : ℂ))) 2 μ := by
    refine dual_mem (by unfold b; fun_prop) n ha fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb x)]
  refine ⟨‖hm.toLp _‖, norm_nonneg _, fun z hz => ?_⟩
  have hv : ‖jetVector n z (hz.trans_lt ha)‖ ≤ 1 * ‖hm.toLp _‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(jet_mem n z (hz.trans_lt ha)).coeFn_toLp, hm.coeFn_toLp] with x hx hy
    rw [jetVector, hx, hy, one_mul, dualRaw, dualRaw, Complex.norm_conj, Complex.norm_conj,
      norm_div, norm_div, Complex.norm_real (b x), Real.norm_eq_abs, abs_of_nonneg (hb x)]
    exact div_le_div_of_nonneg_right (norm_jetSymbol_le n hz x) (norm_nonneg _)
  rw [one_mul] at hv
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  rw [jet_eq_iteratedDeriv]
  exact (norm_iteratedDeriv_fourier_le n z (hz.trans_lt ha) g).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

theorem fourier_K : fourier Theta.K = Arithmetic.Xi := funext Theta.integral_K_eq_Xi

theorem jet_K (n : ℕ) (z : ℂ) (hz : |z.im| < 1) :
    jet n z hz Theta.K = iteratedDeriv n Arithmetic.Xi z := by
  rw [jet_eq_iteratedDeriv, fourier_K]

/-- The strip reproducing kernel before evaluating the beta integral. -/
theorem jetVector_inner (z u : ℂ) (hz : |z.im| < 1) (hu : |u.im| < 1) :
    inner ℂ (jetVector 0 z hz) (jetVector 0 u hu) =
      ∫ x : ℝ, Complex.exp (Complex.I*(z-conj u)*x) / (↑(2 * Real.cosh (2*x)) : ℂ) := by
  change jet 0 z hz (jetVector 0 u hu) = _
  rw [jet_apply]
  apply integral_congr_ae
  filter_upwards [(ae_withDensity_iff measurable_weight).mp (jetVector_ae 0 u hu)] with x hx
  rw [hx (ENNReal.ofReal_pos.mpr (rho_pos x)).ne']
  simp only [pow_zero, mul_one, map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.exp_add]
  ring_nf

#check fourier
#print axioms fourier
#check jetSymbol
#print axioms jetSymbol
#check jetVector
#print axioms jetVector
#check jetVector_ae
#print axioms jetVector_ae
#check jet
#print axioms jet
#check integrable_jet
#print axioms integrable_jet
#check jet_apply
#print axioms jet_apply
#check hasDerivAt_jet_integral
#print axioms hasDerivAt_jet_integral
#check analyticOnNhd_fourier
#print axioms analyticOnNhd_fourier
#check iteratedDeriv_fourier
#print axioms iteratedDeriv_fourier
#check jet_eq_iteratedDeriv
#print axioms jet_eq_iteratedDeriv
#check norm_iteratedDeriv_fourier_le
#print axioms norm_iteratedDeriv_fourier_le
#check jet_substrip_bound
#print axioms jet_substrip_bound
#check fourier_K
#print axioms fourier_K
#check jet_K
#print axioms jet_K
#check jetVector_inner
#print axioms jetVector_inner

end HilbertPolya.Spectral.Translation
