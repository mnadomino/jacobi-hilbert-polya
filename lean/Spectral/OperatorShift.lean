import Spectral.OperatorUnitary

/-! The disk shift on closed translation orbits, paper/quotient.tex §2.3.
Integrate the derivative of tanh on a radial segment. The resulting
sech-squared multiplier is an average of translations in two variables. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology

namespace HilbertPolya.Spectral.Translation

private def shifted (a : DiskSeq) : DiskSeq := by
  refine ⟨fun n => Nat.casesOn (motive := fun _ => ℂ) n 0 (fun i => a i), memℓp_gen ?_⟩
  rw [← summable_nat_add_iff 1]
  exact (lp.hasSum_norm (by norm_num) a).summable

private theorem shifted_norm (a : DiskSeq) : ‖shifted a‖ = ‖a‖ := by
  have h := (hasSum_nat_add_iff' 1).mpr (lp.hasSum_norm (by norm_num) (shifted a))
  have he : ‖shifted a‖ ^ (2 : ENNReal).toReal -
      ∑ i ∈ Finset.range 1, ‖shifted a i‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal :=
    h.unique (lp.hasSum_norm (by norm_num) a)
  have hz : shifted a 0 = 0 := rfl
  simp [hz] at he
  nlinarith [norm_nonneg (shifted a), norm_nonneg a]

def diskShift : DiskSeq →ₗᵢ[ℂ] DiskSeq where
  toFun := shifted
  map_add' a b := by
    apply lp.ext
    funext n
    cases n
    · exact (zero_add (0 : ℂ)).symm
    · rfl
  map_smul' r a := by
    apply lp.ext
    funext n
    cases n
    · exact (smul_zero r (M := ℂ)).symm
    · rfl
  norm_map' := shifted_norm

theorem diskShift_zero (a : DiskSeq) : diskShift a 0 = 0 := rfl

theorem diskShift_succ (a : DiskSeq) (n : ℕ) : diskShift a (n+1) = a n := rfl

theorem diskEval_shift (a : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (diskShift a) w = w * diskEval a w := by
  apply (diskEval_hasSum _ hw).unique
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, diskShift_zero, zero_mul, sub_zero, diskShift_succ,
    pow_succ, mul_assoc, mul_comm, mul_left_comm] using (diskEval_hasSum a hw).mul_left w

def stripShift : X →ₗᵢ[ℂ] X :=
  diskUnitary.symm.toLinearIsometry.comp (diskShift.comp diskUnitary.toLinearIsometry)

theorem diskUnitary_shift (g : X) : diskUnitary (stripShift g) = diskShift (diskUnitary g) :=
  diskUnitary.apply_symm_apply _

theorem fourier_shift (g : X) (z : ℂ) (hz : |z.im| < 1) :
    fourier (stripShift g) z = stripB z * fourier g z := by
  rw [fourier_diskUnitary _ z hz, diskUnitary_shift, diskEval_shift _ (norm_stripB_lt_one _ hz),
    fourier_diskUnitary g z hz]
  ring

namespace Shift

private def k (x : ℝ) := (↑(2 * Real.cosh (2*x)) : ℂ)⁻¹

private theorem k_cont : Continuous k := by
  have hn (x : ℝ) : (↑(2 * Real.cosh (2*x)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos two_pos (Real.cosh_pos _)).ne'
  unfold k
  exact Continuous.inv₀ (by fun_prop) hn

private theorem tail : Integrable (fun x : ℝ => ‖k x‖ * Real.exp |x|) := by
  have h := (integrable_sech Complex.I (by norm_num)).norm.add
    (integrable_sech (-Complex.I) (by norm_num)).norm
  refine h.mono' (k_cont.norm.mul continuous_abs.rexp).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  simp only [Pi.add_apply, k, div_eq_mul_inv, norm_mul, Complex.norm_exp, Complex.I_mul_I,
    mul_neg, neg_neg, neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, mul_comm]
    exact le_add_of_nonneg_left (by positivity)
  · rw [abs_of_nonpos hx, mul_comm]
    exact le_add_of_nonneg_right (by positivity)

private def integrand (g : X) (t : ℝ) (p : ℝ × ℝ) : X :=
  (k p.1 * k p.2) • τ (t * (p.1+p.2)) g

private def bound (g : X) (p : ℝ × ℝ) :=
  (‖k p.1‖ * Real.exp |p.1| * (‖k p.2‖ * Real.exp |p.2|)) * ‖g‖

private theorem dom (g : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    ‖integrand g t p‖ ≤ bound g p := by
  have he : |t * (p.1+p.2)| ≤ |p.1|+|p.2| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (abs_add_le _ _)
  rw [integrand, norm_smul, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((τ (t*(p.1+p.2))).le_of_opNorm_le_of_le
    ((norm_translate _).trans (Real.exp_le_exp.mpr he)) le_rfl) (by positivity)).trans ?_
  rw [Real.exp_add, bound]
  exact le_of_eq (by ring)

private theorem measurable (g : X) (t : ℝ) :
    AEStronglyMeasurable (integrand g t) (volume.prod volume) :=
  (((k_cont.comp continuous_fst).mul (k_cont.comp continuous_snd)).smul
    ((continuous_translate g).comp
      (show Continuous fun p : ℝ × ℝ => t * (p.1+p.2) by fun_prop))).aestronglyMeasurable

private theorem conv_int (g : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (integrand g t) (volume.prod volume) :=
  ((tail.mul_prod tail).mul_const ‖g‖).mono' (measurable g t) (ae_of_all _ (dom g ht))

private def conv (g : X) (t : ℝ) := ∫ p, integrand g t p ∂volume.prod volume

private theorem conv_interval (g : X) : IntervalIntegrable (conv g) volume 0 1 := by
  have h : ContinuousOn (conv g) (Icc 0 1) := by
    refine continuousOn_of_dominated (F := integrand g) (fun t _ => measurable g t)
      (fun _ ht => ae_of_all _ (dom g ht)) ((tail.mul_prod tail).mul_const ‖g‖) ?_
    refine ae_of_all _ fun p => Continuous.continuousOn ?_
    exact ((continuous_translate g).comp
      (show Continuous fun t : ℝ => t * (p.1+p.2) by fun_prop)).const_smul (k p.1 * k p.2)
  exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

def average (g : X) := ∫ t in (0 : ℝ)..1, conv g t

theorem average_mem {K g : X} (hg : g ∈ I K) : average g ∈ I K := by
  rw [← q_zero_iff, average, ← (q K).intervalIntegral_comp_comm (conv_interval g)]
  have h : EqOn (fun t => q K (conv g t)) (fun _ => (0 : Y K)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [conv, ← (q K).integral_comp_comm (conv_int g ht)]
    simp only [integrand, map_smul, ← U_q, (q_zero_iff K g).mpr hg, map_zero, smul_zero,
      integral_zero]
  rw [intervalIntegral.integral_congr h]
  simp


private def ev (r : ℝ) := jet 0 (r : ℂ) (by simp)

private theorem ev_apply (r : ℝ) (g : X) : ev r g = fourier g r := by
  simp [ev, jet_apply, fourier]

private theorem ev_tau (r h : ℝ) (g : X) :
    ev r (τ h g) = Complex.exp (Complex.I*h*r) * ev r g := by
  rw [ev_apply, fourier_translate, ev_apply]

private def m (r t : ℝ) : ℂ :=
  ((stripD : ℂ) / Complex.cosh (stripD * ((t : ℂ)*r))) ^ 2

private theorem ev_conv (g : X) (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ev r (conv g t) = m r t * ev r g := by
  let f := fun x : ℝ => Complex.exp (Complex.I*((t : ℂ)*r)*x) /
    (↑(2 * Real.cosh (2*x)) : ℂ)
  have he : (∫ x : ℝ, f x) = (stripD : ℂ) / Complex.cosh (stripD * ((t : ℂ)*r)) := by
    simpa [stripD, f] using integral_sech ((t : ℂ)*r) (by simp)
  rw [conv, ← (ev r).integral_comp_comm (conv_int g ht), m, ← he, sq,
    ← integral_prod_mul (μ := volume) (ν := volume), ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [integrand, map_smul, smul_eq_mul, ev_tau, f, k, div_eq_mul_inv]
  rw [Complex.ofReal_mul t, Complex.ofReal_add, show
    Complex.I * ((t : ℂ) * (↑p.1 + ↑p.2)) * ↑r =
    Complex.I * ((t : ℂ) * r) * ↑p.1 + Complex.I * ((t : ℂ)*r) * ↑p.2 by ring,
    Complex.exp_add]
  ring

private theorem ev_average (g : X) (r : ℝ) :
    ev r (average g) = (∫ t in (0 : ℝ)..1, m r t) * ev r g := by
  rw [average, ← (ev r).intervalIntegral_comp_comm (conv_interval g),
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ ht => ev_conv g r ht


private theorem cosh_ne (r t : ℝ) :
    Complex.cosh (stripD * ((t : ℂ)*r)) ≠ 0 :=
  strip_cosh_ne_zero _ (by simp)

private theorem radial_deriv (r t : ℝ) :
    HasDerivAt (fun s : ℝ => (stripD : ℂ) * stripB ((s : ℂ)*r)) ((r : ℂ) * m r t) t := by
  let z := (stripD : ℂ) * ((t : ℂ)*r)
  let dz := (stripD : ℂ) * (r : ℂ)
  have hd : HasDerivAt (fun s : ℝ => (stripD : ℂ) * ((s : ℂ)*r)) dz t := by
    simpa [dz] using (((hasDerivAt_id' t).ofReal_comp.mul_const (r : ℂ)).const_mul (stripD : ℂ))
  have hs : HasDerivAt (fun s : ℝ => Complex.sinh (stripD * ((s : ℂ)*r)))
      (Complex.cosh z * dz) t := by
    convert (hd.cexp.sub hd.neg.cexp).div_const 2 using 1
    · rfl
    · unfold Complex.cosh z
      simp only [Pi.neg_apply]
      ring
  have hc : HasDerivAt (fun s : ℝ => Complex.cosh (stripD * ((s : ℂ)*r)))
      (Complex.sinh z * dz) t := by
    convert (hd.cexp.add hd.neg.cexp).div_const 2 using 1
    · rfl
    · unfold Complex.sinh z
      simp only [Pi.neg_apply]
      ring
  convert (hs.div hc (cosh_ne r t)).const_mul (stripD : ℂ) using 1
  · rfl
  · change (r : ℂ) * ((stripD : ℂ) / Complex.cosh z) ^ 2 =
      (stripD : ℂ) * ((Complex.cosh z * dz * Complex.cosh z -
        Complex.sinh z * (Complex.sinh z * dz)) / Complex.cosh z ^ 2)
    rw [show Complex.cosh z * dz * Complex.cosh z - Complex.sinh z * (Complex.sinh z * dz)
      = (Complex.cosh z ^ 2 - Complex.sinh z ^ 2) * dz by ring,
      Complex.cosh_sq_sub_sinh_sq, div_pow]
    unfold dz
    ring

private theorem radial (r : ℝ) :
    (r : ℂ) * (∫ t in (0 : ℝ)..1, m r t) = (stripD : ℂ) * stripB r := by
  have hc : Continuous (m r) := by
    unfold m
    exact (continuous_const.div (by fun_prop) (cosh_ne r)).pow _
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => radial_deriv r t) ((continuous_const.mul hc).intervalIntegrable _ _)]
  simp [stripB, Complex.tanh_eq_sinh_div_cosh]

private theorem phase (r h : ℝ) :
    (Complex.I * r) * (∫ t in (0 : ℝ)..h, Complex.exp (Complex.I*t*r)) =
      Complex.exp (Complex.I*h*r) - 1 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I*s*r))
      (Complex.I * r * Complex.exp (Complex.I*t*r)) t := by
    simpa [mul_comm] using
      (((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).mul_const (r : ℂ)).cexp
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private def orbitIntegral (g : X) (h : ℝ) := ∫ t in (0 : ℝ)..h, τ t g

private theorem ev_orbit (g : X) (r h : ℝ) :
    ev r (orbitIntegral g h) =
      (∫ t in (0 : ℝ)..h, Complex.exp (Complex.I*t*r)) * ev r g := by
  rw [orbitIntegral, ← (ev r).intervalIntegral_comp_comm
    ((continuous_translate g).intervalIntegrable _ _), ← intervalIntegral.integral_mul_const]
  simp only [ev_tau]


/-- The increment formula has no division by the Fourier frequency. -/
theorem average_increment (g : X) (h : ℝ) :
    average (τ h g - g) =
      (Complex.I * stripD) • (∫ t in (0 : ℝ)..h, τ t (stripShift g)) := by
  apply fourier_real_injective
  funext r
  change fourier _ (r : ℂ) = fourier _ (r : ℂ)
  rw [← ev_apply, ← ev_apply]
  change ev r _ = ev r ((Complex.I * stripD) • orbitIntegral (stripShift g) h)
  have hs : ev r (stripShift g) = stripB r * ev r g := by
    rw [ev_apply, fourier_shift _ _ (by simp), ev_apply]
  rw [ev_average, map_sub, ev_tau, map_smul, smul_eq_mul, ev_orbit, hs,
    ← sub_one_mul, ← phase]
  calc
    _ = Complex.I * ((r : ℂ) * (∫ t in (0 : ℝ)..1, m r t)) *
        (∫ t in (0 : ℝ)..h, Complex.exp (Complex.I*t*r)) * ev r g := by ring
    _ = _ := by rw [radial]; ring

theorem invariant {K g : X} (hg : g ∈ I K) : stripShift g ∈ I K := by
  have hz (h : ℝ) : τ h g - g ∈ I K := by
    rw [← q_zero_iff, map_sub, ← U_q, (q_zero_iff K g).mpr hg, map_zero, sub_zero]
  have hp (h : ℝ) : q K (orbitIntegral (stripShift g) h) = 0 := by
    have he := (q_zero_iff K _).mpr (average_mem (hz h))
    rw [average_increment, map_smul] at he
    have hd : 0 < stripD := by unfold stripD; positivity
    exact (smul_eq_zero.mp he).resolve_left
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne'))
  have hder : HasDerivAt (orbitIntegral (stripShift g)) (stripShift g) 0 := by
    have hc := continuous_translate (stripShift g)
    have hd : HasDerivAt (orbitIntegral (stripShift g)) (τ 0 (stripShift g)) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    rwa [translate_zero] at hd
  have h0 : HasDerivAt ((q K) ∘ orbitIntegral (stripShift g)) (q K (stripShift g)) 0 :=
    ((q K).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hder
  rw [← q_zero_iff]
  exact h0.unique (by
    rw [show (q K) ∘ orbitIntegral (stripShift g) = fun _ => 0 from funext hp]
    exact hasDerivAt_const _ _)

end Shift

theorem diskShift_mem_orbit {K : X} {a : DiskSeq}
    (ha : diskUnitary.symm a ∈ I K) : diskUnitary.symm (diskShift a) ∈ I K := by
  have h := Shift.invariant ha
  change diskUnitary.symm (diskShift (diskUnitary (diskUnitary.symm a))) ∈ I K at h
  rwa [diskUnitary.apply_symm_apply] at h

theorem diskShift_orbit_K :
    Set.MapsTo diskShift (diskUnitary '' (I Theta.K : Set X))
      (diskUnitary '' (I Theta.K : Set X)) := by
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨stripShift g, Shift.invariant hg, diskUnitary_shift g⟩


#check diskShift
#print axioms diskShift
#check diskShift_zero
#print axioms diskShift_zero
#check diskShift_succ
#print axioms diskShift_succ
#check diskEval_shift
#print axioms diskEval_shift
#check stripShift
#print axioms stripShift
#check diskUnitary_shift
#print axioms diskUnitary_shift
#check fourier_shift
#print axioms fourier_shift
#check Shift.average
#print axioms Shift.average
#check Shift.average_mem
#print axioms Shift.average_mem
#check Shift.average_increment
#print axioms Shift.average_increment
#check Shift.invariant
#print axioms Shift.invariant
#check diskShift_mem_orbit
#print axioms diskShift_mem_orbit
#check diskShift_orbit_K
#print axioms diskShift_orbit_K

end HilbertPolya.Spectral.Translation
