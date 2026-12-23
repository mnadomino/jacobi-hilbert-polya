import Spectral.CompactGamma
import Spectral.CompactTails
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The compact-test arithmetic line shift, including the residue and Euler terms. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Real
open MeasureTheory Complex Set Filter Topology Interval

namespace HilbertPolya.Spectral.CompactTrace

open scoped ComplexConjugate
open HilbertPolya.Spectral.PrimeBands (line eulerTerm lineArch lineIntegral line_log line_sum line_exchange)
open HilbertPolya.Spectral.Arithmetic (xi)

/-- Digamma conjugation symmetry psi(conj s) = conj psi(s) for Re s > 0
(closes the Haiku hypothesis `hconj`; from `Gamma_conj` by differentiation). -/
theorem digamma_conj (s : ℂ) (hs : 0 < s.re) :
    Complex.digamma (conj s) = conj (Complex.digamma s) := by
  have hs' : 0 < (conj s).re := by simpa using hs
  have h1 := (Digamma.digamma_limit hs).star
  have h2 := Digamma.digamma_limit hs'
  have hp : ∀ n : ℕ, star ((Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), 1 / (s + j)) =
      (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), 1 / (conj s + j) := by
    intro n
    rw [Complex.star_def, map_sub, map_sum, Complex.conj_ofReal]
    simp
  have h3 : Tendsto (fun n : ℕ => (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), 1 / (conj s + j))
      atTop (𝓝 (star (Complex.digamma s))) :=
    Tendsto.congr hp h1
  exact tendsto_nhds_unique h2 h3
/-- J_f is entire (f_e is continuous with compact support). -/
theorem Jf_differentiable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Differentiable ℂ (Jf f) := by
  intro w₀
  have hcont : Continuous (fe f) := (fe_smooth hf).continuous
  have hcomp := fe_compact hc
  obtain ⟨R, hR⟩ := hcomp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hsupp : ∀ x : ℝ, fe f x ≠ 0 → |x| ≤ R := by
    intro x hx
    have : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport _ hx)
    simpa using this
  set bound : ℝ → ℝ := fun x => ‖fe f x‖ * |x| * Real.exp ((‖w₀‖ + 1 + 1 / 2) * |x|) with hb
  have hint : Integrable (fun x : ℝ => fe f x * Complex.exp ((w₀ - 1 / 2) * (x : ℂ))) :=
    (hcont.mul (by fun_prop)).integrable_of_hasCompactSupport hcomp.mul_right
  have hbint : Integrable bound := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hcont.norm.mul continuous_abs).mul (by fun_prop)
    · have h1 : HasCompactSupport (fun x : ℝ => ‖fe f x‖ * |x|) := hcomp.norm.mul_right
      exact h1.mul_right
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume)
    (F := fun (w : ℂ) (x : ℝ) => fe f x * Complex.exp ((w - 1 / 2) * (x : ℂ)))
    (F' := fun (w : ℂ) (x : ℝ) => fe f x * ((x : ℂ) * Complex.exp ((w - 1 / 2) * (x : ℂ))))
    (x₀ := w₀) (bound := bound) (s := Metric.ball w₀ 1) (Metric.ball_mem_nhds w₀ one_pos)
    (Filter.Eventually.of_forall fun w => (hcont.mul (by fun_prop)).aestronglyMeasurable)
    hint ((hcont.mul (by fun_prop)).aestronglyMeasurable) ?_ hbint ?_
  · exact (key.2).differentiableAt
  · refine ae_of_all _ fun x w hw => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    by_cases hx : fe f x = 0
    · simp [hx, hb]
    · have hxR := hsupp x hx
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, hb]
      have hre : ((w - 1 / 2) * (x : ℂ)).re ≤ (‖w₀‖ + 1 + 1 / 2) * |x| := by
        have h1 : ((w - 1 / 2) * (x : ℂ)).re = (w.re - 1 / 2) * x := by simp [Complex.mul_re]
        rw [h1]
        have hw1 : |w.re - 1 / 2| ≤ ‖w₀‖ + 1 + 1 / 2 := by
          have : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
          have : ‖w‖ ≤ ‖w₀‖ + 1 := by
            have := norm_le_norm_add_norm_sub' w w₀ 
            linarith [this, norm_sub_rev w w₀]
          calc |w.re - 1 / 2| ≤ |w.re| + |1 / 2| := abs_sub _ _
            _ ≤ _ := by norm_num; linarith
        calc (w.re - 1 / 2) * x ≤ |(w.re - 1 / 2) * x| := le_abs_self _
          _ = |w.re - 1 / 2| * |x| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right hw1 (abs_nonneg x)
      have := Real.exp_le_exp.mpr hre
      calc ‖fe f x‖ * (|x| * Real.exp ((w - 1 / 2) * (x : ℂ)).re)
          ≤ ‖fe f x‖ * (|x| * Real.exp ((‖w₀‖ + 1 + 1 / 2) * |x|)) := by gcongr
        _ = _ := by ring
  · refine ae_of_all _ fun x w _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => (w - 1 / 2) * (x : ℂ)) (x : ℂ) w := by
      simpa using ((hasDerivAt_id w).sub_const (1 / 2 : ℂ)).mul_const (x : ℂ)
    have h2 := (h1.cexp).const_mul (fe f x)
    convert h2 using 1
    ring

/-- psi(w/2) is holomorphic for Re w > 0. -/
theorem digamma_half_diffOn : DifferentiableOn ℂ (fun w : ℂ => Complex.digamma (w / 2))
    {w : ℂ | 0 < w.re} := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    change 0 < z.re at hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m h
    rw [h, Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have hpsi : DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
    have : DifferentiableOn ℂ (fun z => deriv Complex.Gamma z / Complex.Gamma z) {z : ℂ | 0 < z.re} :=
      (hd.deriv ho).div hd (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)
    refine this.congr (fun z _ => ?_)
    rw [Complex.digamma_def, logDeriv_apply]
  intro w hw
  have hw2 : w / 2 ∈ {z : ℂ | 0 < z.re} := by
    change 0 < (w / 2).re
    have : (w / 2).re = w.re / 2 := by simp
    rw [this]; exact half_pos hw
  exact ((hpsi (w / 2) hw2).comp w ((differentiableAt_id.div_const 2).differentiableWithinAt)
    (fun x hx => by
      change 0 < (x / 2).re
      have : (x / 2).re = x.re / 2 := by simp
      rw [this]; exact half_pos hx))


/-- Rectangle integral in the form used by Mathlib's Cauchy theorem. -/
def rectInt (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, F (x + z.im * Complex.I)) -
    (∫ x : ℝ in z.re..w.re, F (x + w.im * Complex.I)) +
    Complex.I • (∫ y : ℝ in z.im..w.im, F (w.re + y * Complex.I)) -
    Complex.I • (∫ y : ℝ in z.im..w.im, F (z.re + y * Complex.I))

/-- The holomorphic part of the archimedean multiplier. -/
def A0 (w : ℂ) : ℂ := 1 / w + (Complex.digamma (w / 2) - (Real.log π : ℂ)) / 2

/-- J_f * (lineArch - 1/(w-1)) plus the removable part of (J_f(w) - J_f(1))/(w-1). -/
def Hh (f : ℝ → ℂ) (w : ℂ) : ℂ := Jf f w * A0 w + dslope (Jf f) 1 w

theorem lineArch_eq (w : ℂ) : lineArch w = A0 w + 1 / (w - 1) := by
  unfold lineArch A0; ring

theorem G_eq (f : ℝ → ℂ) (w : ℂ) (hw : w ≠ 1) :
    Jf f w * lineArch w = Hh f w + Jf f 1 * (1 / (w - 1)) := by
  have h : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  rw [lineArch_eq, Hh, dslope_of_ne _ hw, slope_def_field]
  field_simp
  ring

theorem Hh_diffOn {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    DifferentiableOn ℂ (Hh f) {w : ℂ | 0 < w.re} := by
  have hJ : Differentiable ℂ (Jf f) := Jf_differentiable hf hc
  have hds : Differentiable ℂ (dslope (Jf f) 1) := by
    have := (Complex.differentiableOn_dslope (s := Set.univ) (c := (1 : ℂ)) Filter.univ_mem).mpr
      hJ.differentiableOn
    exact differentiableOn_univ.mp this
  have hA : DifferentiableOn ℂ A0 {w : ℂ | 0 < w.re} := by
    unfold A0
    refine DifferentiableOn.add ?_ ?_
    · refine DifferentiableOn.div (differentiableOn_const _) differentiableOn_id ?_
      intro w hw h0
      have : w.re = 0 := by rw [h0]; simp
      exact absurd hw (by simp [this])
    · exact ((digamma_half_diffOn.sub_const _).div_const _)
  exact (hJ.differentiableOn.mul hA).add hds.differentiableOn

theorem edge_split (F H q : ℂ → ℂ) (c : ℂ) (S S' : Set ℂ) (a b : ℝ) (γ : ℝ → ℂ)
    (hγ : Continuous γ) (hH : ContinuousOn H S) (hq : ContinuousOn q S')
    (hm : ∀ x ∈ Set.uIcc a b, γ x ∈ S ∧ γ x ∈ S' ∧ F (γ x) = H (γ x) + c * q (γ x)) :
    ∫ x in a..b, F (γ x) = (∫ x in a..b, H (γ x)) + c * ∫ x in a..b, q (γ x) := by
  have h1 : IntervalIntegrable (fun x => H (γ x)) volume a b :=
    (hH.comp hγ.continuousOn (fun x hx => (hm x hx).1)).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => q (γ x)) volume a b :=
    (hq.comp hγ.continuousOn (fun x hx => (hm x hx).2.1)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 (h2.const_mul c)]
  exact intervalIntegral.integral_congr (fun x hx => (hm x hx).2.2)

theorem rect_split (F H q : ℂ → ℂ) (c : ℂ) (S S' : Set ℂ) (z w : ℂ)
    (hH : ContinuousOn H S) (hq : ContinuousOn q S')
    (hh : ∀ x ∈ Set.uIcc z.re w.re, ∀ y ∈ ({z.im, w.im} : Set ℝ),
      ((x : ℂ) + y * Complex.I) ∈ S ∧ ((x : ℂ) + y * Complex.I) ∈ S' ∧
      F ((x : ℂ) + y * Complex.I) = H ((x : ℂ) + y * Complex.I) + c * q ((x : ℂ) + y * Complex.I))
    (hv : ∀ y ∈ Set.uIcc z.im w.im, ∀ x ∈ ({z.re, w.re} : Set ℝ),
      ((x : ℂ) + y * Complex.I) ∈ S ∧ ((x : ℂ) + y * Complex.I) ∈ S' ∧
      F ((x : ℂ) + y * Complex.I) = H ((x : ℂ) + y * Complex.I) + c * q ((x : ℂ) + y * Complex.I)) :
    rectInt F z w = rectInt H z w + c * rectInt q z w := by
  unfold rectInt
  rw [edge_split F H q c S S' z.re w.re (fun x : ℝ => (x : ℂ) + z.im * Complex.I)
        (by fun_prop) hH hq (fun x hx => hh x hx _ (by simp)),
      edge_split F H q c S S' z.re w.re (fun x : ℝ => (x : ℂ) + w.im * Complex.I)
        (by fun_prop) hH hq (fun x hx => hh x hx _ (by simp)),
      edge_split F H q c S S' z.im w.im (fun y : ℝ => (w.re : ℂ) + y * Complex.I)
        (by fun_prop) hH hq (fun y hy => hv y hy _ (by simp)),
      edge_split F H q c S S' z.im w.im (fun y : ℝ => (z.re : ℂ) + y * Complex.I)
        (by fun_prop) hH hq (fun y hy => hv y hy _ (by simp))]
  simp only [smul_eq_mul]
  ring


/-- Cauchy's theorem for the holomorphic part on the rectangle [1/2,2] x [-T,T]. -/
theorem rect_Hh {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (T : ℝ) :
    rectInt (Hh f) ⟨1 / 2, -T⟩ ⟨2, T⟩ = 0 := by
  have H : DifferentiableOn ℂ (Hh f) (Set.uIcc (⟨1 / 2, -T⟩ : ℂ).re (⟨2, T⟩ : ℂ).re ×ℂ
      Set.uIcc (⟨1 / 2, -T⟩ : ℂ).im (⟨2, T⟩ : ℂ).im) := by
    refine (Hh_diffOn hf hc).mono ?_
    intro p hp
    have h1 : p.re ∈ Set.uIcc (1 / 2 : ℝ) 2 := hp.1
    rw [Set.uIcc_of_le (by norm_num)] at h1
    show 0 < p.re
    linarith [h1.1]
  exact integral_boundary_rect_eq_zero_of_differentiableOn (Hh f) _ _ H

/-- Residue computation on the rectangle: G = J_f * lineArch has the same rectangle integral
as J_f(1) * 1/(w-1). -/
theorem rect_G {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {T : ℝ} (hT : 0 < T) :
    rectInt (fun w => Jf f w * lineArch w) ⟨1 / 2, -T⟩ ⟨2, T⟩ =
      Jf f 1 * rectInt (fun w => 1 / (w - 1)) ⟨1 / 2, -T⟩ ⟨2, T⟩ := by
  have hqc : ContinuousOn (fun w : ℂ => 1 / (w - 1)) {w : ℂ | w ≠ 1} :=
    ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr hw)
  have h := rect_split (fun w => Jf f w * lineArch w) (Hh f) (fun w => 1 / (w - 1)) (Jf f 1)
    {w : ℂ | 0 < w.re} {w : ℂ | w ≠ 1} ⟨1 / 2, -T⟩ ⟨2, T⟩ (Hh_diffOn hf hc).continuousOn hqc ?_ ?_
  · rw [h, rect_Hh hf hc T, zero_add]
  · intro x hx y hy
    have hx' : x ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      have : x ∈ Set.uIcc (1 / 2 : ℝ) 2 := hx
      rwa [Set.uIcc_of_le (by norm_num)] at this
    have hy' : y = -T ∨ y = T := by simpa using hy
    have hne : ((x : ℂ) + y * Complex.I) ≠ 1 := by
      intro h1
      have := congrArg Complex.im h1
      simp at this
      rcases hy' with rfl | rfl <;> linarith
    refine ⟨?_, hne, G_eq f _ hne⟩
    show 0 < ((x : ℂ) + y * Complex.I).re
    simp; linarith [hx'.1]
  · intro y hy x hx
    have hx' : x = 1 / 2 ∨ x = 2 := by simpa using hx
    have hne : ((x : ℂ) + y * Complex.I) ≠ 1 := by
      intro h1
      have := congrArg Complex.re h1
      simp at this
      rcases hx' with rfl | rfl <;> norm_num at this
    refine ⟨?_, hne, G_eq f _ hne⟩
    show 0 < ((x : ℂ) + y * Complex.I).re
    simp; rcases hx' with rfl | rfl <;> norm_num


/-- Antiderivative computation: for real c != 0,
int_{-T}^{T} I/(c + i y) dy = 2 I arctan(T/c). -/
theorem vert_pole (c : ℝ) (hc : c ≠ 0) (T : ℝ) :
    ∫ y : ℝ in (-T)..T, Complex.I * (1 / ((c : ℂ) + (y : ℂ) * Complex.I)) =
      2 * Complex.I * ((Real.arctan (T / c) : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun t =>
    (((1 / 2 : ℝ) * Real.log (c ^ 2 + t ^ 2) : ℝ) : ℂ) + Complex.I * ((Real.arctan (t / c) : ℝ) : ℂ)
  have hderiv : ∀ t : ℝ, HasDerivAt F (Complex.I * (1 / ((c : ℂ) + (t : ℂ) * Complex.I))) t := by
    intro t
    have hpos : (0 : ℝ) < c ^ 2 + t ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => c ^ 2 + t ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).const_add (c ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (c ^ 2 + t ^ 2))
        ((1 / 2 : ℝ) * (2 * t / (c ^ 2 + t ^ 2))) t :=
      (h1.log hpos.ne').const_mul (1 / 2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (1 / (1 + (t / c) ^ 2) * (1 / c)) t := by
      have := ((hasDerivAt_id t).div_const c).arctan
      simpa using this
    have h4 := (h2.ofReal_comp).add ((h3.ofReal_comp).const_mul Complex.I)
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hden : (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      exact hc this
    have hNn : (((c ^ 2 + t ^ 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have realA : (1 / 2 : ℝ) * (2 * t / (c ^ 2 + t ^ 2)) = t / (c ^ 2 + t ^ 2) := by
      field_simp
    have realB : 1 / (1 + (t / c) ^ 2) * (1 / c) = c / (c ^ 2 + t ^ 2) := by
      field_simp
    have hC : (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I) =
        ((c : ℂ) - (t : ℂ) * Complex.I) / (((c ^ 2 + t ^ 2 : ℝ)) : ℂ) := by
      rw [div_eq_div_iff hden hNn]
      push_cast
      linear_combination (t : ℂ) ^ 2 * Complex.I_sq
    have hval : (((1 / 2 : ℝ) * (2 * t / (c ^ 2 + t ^ 2)) : ℝ) : ℂ) +
        Complex.I * (((1 / (1 + (t / c) ^ 2) * (1 / c) : ℝ)) : ℂ) =
        Complex.I * (1 / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [hC, realA, realB]
      push_cast
      push_cast at hNn
      field_simp
      linear_combination (t : ℂ) * Complex.I_sq
    exact h4.congr_deriv hval
  have hint : IntervalIntegrable (fun t : ℝ => Complex.I * (1 / ((c : ℂ) + (t : ℂ) * Complex.I)))
      volume (-T) T := by
    apply Continuous.intervalIntegrable
    apply Continuous.mul continuous_const
    apply Continuous.div continuous_const (by fun_prop)
    intro t h0
    have := congrArg Complex.re h0
    simp at this
    exact hc this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  simp only [F]
  have e1 : (-T) / c = -(T / c) := neg_div c T |>.symm ▸ rfl
  rw [show (-T) / c = -(T / c) by ring, Real.arctan_neg]
  simp only [neg_sq]
  push_cast
  ring


theorem vert_eq (a : ℝ) (ha : a - 1 ≠ 0) (T : ℝ) :
    Complex.I • ∫ y : ℝ in (-T)..T, (1 : ℂ) / (((a : ℂ) + (y : ℂ) * Complex.I) - 1) =
      2 * Complex.I * ((Real.arctan (T / (a - 1)) : ℝ) : ℂ) := by
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul, ← vert_pole (a - 1) ha T]
  refine intervalIntegral.integral_congr (fun y _ => ?_)
  congr 3
  push_cast
  ring

theorem horiz_bound (y : ℝ) (hy : y ≠ 0) :
    ‖∫ x : ℝ in (1 / 2 : ℝ)..2, (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - 1)‖ ≤
      3 / 2 * (1 / |y|) := by
  have hy' : 0 < |y| := abs_pos.mpr hy
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 / 2 : ℝ)) (b := 2) (C := 1 / |y|)
    (f := fun x : ℝ => (1 : ℂ) / (((x : ℂ) + (y : ℂ) * Complex.I) - 1))
    (fun x _ => by
      rw [norm_div, norm_one]
      have h1 : |y| ≤ ‖((x : ℂ) + (y : ℂ) * Complex.I) - 1‖ := by
        have := Complex.abs_im_le_norm (((x : ℂ) + (y : ℂ) * Complex.I) - 1)
        simpa using this
      exact one_div_le_one_div_of_le hy' h1)
  norm_num at this ⊢
  linarith

theorem pole_limit :
    Tendsto (fun T : ℝ => rectInt (fun w => 1 / (w - 1)) ⟨1 / 2, -T⟩ ⟨2, T⟩) atTop
      (𝓝 (2 * (π : ℂ) * Complex.I)) := by
  have heq : ∀ T : ℝ, rectInt (fun w => 1 / (w - 1)) ⟨1 / 2, -T⟩ ⟨2, T⟩ =
      ((∫ x : ℝ in (1 / 2 : ℝ)..2, (1 : ℂ) / (((x : ℂ) + (-T : ℝ) * Complex.I) - 1)) -
        (∫ x : ℝ in (1 / 2 : ℝ)..2, (1 : ℂ) / (((x : ℂ) + (T : ℝ) * Complex.I) - 1))) +
      (2 * Complex.I * ((Real.arctan (T / (2 - 1)) : ℝ) : ℂ) -
        2 * Complex.I * ((Real.arctan (T / (1 / 2 - 1)) : ℝ) : ℂ)) := by
    intro T
    have h2 := vert_eq 2 (by norm_num) T
    have h12 := vert_eq (1 / 2) (by norm_num) T
    unfold rectInt
    simp only [Complex.ofReal_ofNat] at h2 ⊢
    push_cast at h12 ⊢
    rw [h2, h12]
    ring
  have hT1 : Tendsto (fun T : ℝ => (∫ x : ℝ in (1 / 2 : ℝ)..2, (1 : ℂ) / (((x : ℂ) + (-T : ℝ) * Complex.I) - 1)) -
        (∫ x : ℝ in (1 / 2 : ℝ)..2, (1 : ℂ) / (((x : ℂ) + (T : ℝ) * Complex.I) - 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun T : ℝ => 3 * (1 / |T|)) atTop (𝓝 0) := by
      have : Tendsto (fun T : ℝ => 1 / |T|) atTop (𝓝 0) := by
        exact Tendsto.congr (fun T => by simp [one_div]) (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop)
      simpa using this.const_mul 3
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    have hn := horiz_bound (-T) (neg_ne_zero.mpr hT.ne')
    have hp := horiz_bound T hT.ne'
    rw [abs_neg] at hn
    calc _ ≤ ‖∫ x : ℝ in (1 / 2 : ℝ)..2, (1 : ℂ) / (((x : ℂ) + (-T : ℝ) * Complex.I) - 1)‖ +
          ‖∫ x : ℝ in (1 / 2 : ℝ)..2, (1 : ℂ) / (((x : ℂ) + (T : ℝ) * Complex.I) - 1)‖ := norm_sub_le _ _
      _ ≤ 3 / 2 * (1 / |T|) + 3 / 2 * (1 / |T|) := add_le_add hn hp
      _ = 3 * (1 / |T|) := by ring
  have hA1 : Tendsto (fun T : ℝ => 2 * Complex.I * ((Real.arctan (T / (2 - 1)) : ℝ) : ℂ)) atTop
      (𝓝 (2 * Complex.I * ((π / 2 : ℝ) : ℂ))) := by
    refine Tendsto.const_mul _ (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
    have : Tendsto (fun T : ℝ => T / (2 - 1)) atTop atTop := by
      have e : (fun T : ℝ => T / (2 - 1)) = id := by funext T; norm_num
      rw [e]; exact tendsto_id
    exact (Real.tendsto_arctan_atTop.comp this).mono_right nhdsWithin_le_nhds
  have hA2 : Tendsto (fun T : ℝ => 2 * Complex.I * ((Real.arctan (T / (1 / 2 - 1)) : ℝ) : ℂ)) atTop
      (𝓝 (2 * Complex.I * ((-(π / 2) : ℝ) : ℂ))) := by
    refine Tendsto.const_mul _ (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
    have : Tendsto (fun T : ℝ => T / (1 / 2 - 1)) atTop atBot := by
      have e : (fun T : ℝ => T / (1 / 2 - 1)) = fun T : ℝ => -(2 * T) := by
        funext T; ring
      rw [e]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    exact (Real.tendsto_arctan_atBot.comp this).mono_right nhdsWithin_le_nhds
  have := hT1.add (hA1.sub hA2)
  rw [funext heq]
  convert this using 2
  push_cast
  ring


/-- G = J_f * lineArch. -/
def GG (f : ℝ → ℂ) (w : ℂ) : ℂ := Jf f w * lineArch w

theorem GG_split (f : ℝ → ℂ) (w : ℂ) :
    GG f w = Jf f w * (1 / w + 1 / (w - 1)) + gamPart f w := by
  unfold GG lineArch gamPart; ring

/-- Uniform quadratic decay of G on the strip, away from the pole w = 1
(i.e. on the two lines Re w = 1/2, 2 and for |Im w| >= 1). -/
theorem GG_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 2 →
      (1 ≤ |w.im| ∨ w.re = 2 ∨ w.re = 1 / 2) → (1 + |w.im|) ^ 2 * ‖GG f w‖ ≤ M := by
  obtain ⟨M1, hM1, hg⟩ := gam_decay hf hc
  obtain ⟨C2, hC2⟩ := Jf_decay hf hc 2 2
  refine ⟨4 * |C2| + M1, by positivity, fun w h1 h2 hcase => ?_⟩
  have hre2 : |w.re| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hw0 : 1 / 2 ≤ ‖w‖ := by
    have : w.re ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
    linarith
  have hw1 : 1 / 2 ≤ ‖w - 1‖ := by
    rcases hcase with hh | hh | hh
    · have := Complex.abs_im_le_norm (w - 1)
      simp at this
      linarith
    · have := Complex.abs_re_le_norm (w - 1)
      simp at this
      rw [hh] at this
      norm_num at this
      linarith
    · have := Complex.abs_re_le_norm (w - 1)
      simp at this
      rw [hh] at this
      norm_num at this
      linarith
  have hrat : ‖1 / w + 1 / (w - 1)‖ ≤ 4 := by
    have a1 : ‖1 / w‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
    have a2 : ‖1 / (w - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hJ := hC2 w hre2
  rw [GG_split]
  have hgw := hg w h1 h2
  calc (1 + |w.im|) ^ 2 * ‖Jf f w * (1 / w + 1 / (w - 1)) + gamPart f w‖
      ≤ (1 + |w.im|) ^ 2 * (‖Jf f w‖ * 4 + ‖gamPart f w‖) := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        gcongr
    _ = 4 * ((1 + |w.im|) ^ 2 * ‖Jf f w‖) + (1 + |w.im|) ^ 2 * ‖gamPart f w‖ := by ring
    _ ≤ 4 * |C2| + M1 := by
        have := hJ.trans (le_abs_self C2)
        linarith

/-- Continuity of G away from the pole, on Re w > 0. -/
theorem GG_continuousOn {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContinuousOn (GG f) {w : ℂ | 0 < w.re ∧ w ≠ 1} := by
  have hqc : ContinuousOn (fun w : ℂ => 1 / (w - 1)) {w : ℂ | w ≠ 1} :=
    ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr hw)
  have h1 : ContinuousOn (fun w => Hh f w + Jf f 1 * (1 / (w - 1))) {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    ((Hh_diffOn hf hc).continuousOn.mono (fun w hw => hw.1)).add
      (continuousOn_const.mul (hqc.mono (fun w hw => hw.2)))
  exact h1.congr (fun w hw => G_eq f w hw.2)

/-- Integrability of G along the vertical lines Re w = 2 and Re w = 1/2. -/
theorem GG_line_int {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (σ : ℝ) (hσ : σ = 2 ∨ σ = 1 / 2) :
    Integrable (fun t : ℝ => GG f ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨M, hM0, hM⟩ := GG_decay hf hc
  have hσ1 : 1 / 2 ≤ σ ∧ σ ≤ 2 := by rcases hσ with rfl | rfl <;> norm_num
  have hcont : Continuous (fun t : ℝ => GG f ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    refine continuousOn_univ.mp ?_
    have := (GG_continuousOn hf hc).comp (f := fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
      (by fun_prop : Continuous _).continuousOn (s := Set.univ) (fun t _ => by
        refine ⟨by simp; linarith [hσ1.1], ?_⟩
        intro h1
        have := congrArg Complex.re h1
        simp at this
        rcases hσ with rfl | rfl <;> norm_num at this)
    exact this
  have hbound : ∀ t : ℝ, ‖GG f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have hw := hM ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith [hσ1.1])
      (by simp; linarith [hσ1.2]) (Or.inr (by simpa using hσ))
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [him, ← Real.norm_eq_abs] at hw
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    have hp : (0 : ℝ) < (1 + ‖t‖) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hp]
    linarith [mul_comm ((1 + ‖t‖) ^ 2) ‖GG f ((σ : ℂ) + (t : ℂ) * Complex.I)‖]
  have hint : Integrable (fun t : ℝ => M * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    Integrable.const_mul (integrable_one_add_norm (r := 2) (by norm_num)) M
  exact Integrable.mono' hint hcont.aestronglyMeasurable (ae_of_all _ hbound)


/-- Horizontal edge of G tends to 0. -/
theorem GG_edge {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in (1 / 2 : ℝ)..2, GG f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := GG_decay hf hc
  have hlim : Tendsto (fun T : ℝ => 3 / 2 * (M / (1 + |T|) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun H : ℝ => 1 + |H|) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop
    have hd : Tendsto (fun H : ℝ => (1 + |H|) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp h1
    have := (tendsto_const_nhds (x := M)).div_atTop hd
    simpa using this.const_mul (3 / 2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have habs : |sgn * T| = |T| := by
    rcases hsgn with rfl | rfl <;> simp
  have hp : (0 : ℝ) < (1 + |T|) ^ 2 := by positivity
  have hT1 : (1 : ℝ) ≤ |T| := by rw [abs_of_nonneg (by linarith)]; exact hT
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1 / 2 : ℝ)) (b := 2) (C := M / (1 + |T|) ^ 2)
    (f := fun x : ℝ => GG f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
    (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx
      have him : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im = sgn * T := by simp
      have hw := hM ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) (by simp; linarith [hx.1])
        (by simp; linarith [hx.2]) (Or.inl (by rw [him, habs]; exact hT1))
      rw [him, habs] at hw
      rw [le_div_iff₀ hp]
      linarith [mul_comm ((1 + |T|) ^ 2) ‖GG f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖])
  norm_num at this ⊢
  linarith

/-- The contour shift with residue, closing `hshift` (up to the cast `line`/`cen`). -/
theorem shift_core {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ t : ℝ, GG f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, GG f (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      2 * (π : ℂ) * Jf f 1 := by
  have hI2 := GG_line_int hf hc 2 (Or.inl rfl)
  have hI12 := GG_line_int hf hc (1 / 2) (Or.inr rfl)
  set V : ℝ → ℝ → ℂ := fun σ T => ∫ y : ℝ in (-T)..T, GG f ((σ : ℂ) + (y : ℂ) * Complex.I) with hV
  have hV2 : Tendsto (fun T : ℝ => V 2 T) atTop
      (𝓝 (∫ t : ℝ, GG f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hI2 tendsto_neg_atTop_atBot tendsto_id
  have hV12 : Tendsto (fun T : ℝ => V (1 / 2) T) atTop
      (𝓝 (∫ t : ℝ, GG f (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hI12 tendsto_neg_atTop_atBot tendsto_id
  have he1 := GG_edge hf hc (-1) (Or.inr rfl)
  have he2 := GG_edge hf hc 1 (Or.inl rfl)
  have hE : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in (1 / 2 : ℝ)..2, GG f ((x : ℂ) + ((-1 * T : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ in (1 / 2 : ℝ)..2, GG f ((x : ℂ) + ((1 * T : ℝ) : ℂ) * Complex.I)) +
      Complex.I • V 2 T - Complex.I • V (1 / 2) T) atTop
      (𝓝 (0 - 0 + Complex.I • (∫ t : ℝ, GG f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t : ℝ, GG f (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) :=
    ((he1.sub he2).add (hV2.const_smul Complex.I)).sub (hV12.const_smul Complex.I)
  have hE2 : Tendsto (fun T : ℝ =>
      (∫ x : ℝ in (1 / 2 : ℝ)..2, GG f ((x : ℂ) + ((-1 * T : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ in (1 / 2 : ℝ)..2, GG f ((x : ℂ) + ((1 * T : ℝ) : ℂ) * Complex.I)) +
      Complex.I • V 2 T - Complex.I • V (1 / 2) T) atTop
      (𝓝 (Jf f 1 * (2 * (π : ℂ) * Complex.I))) := by
    have hp := pole_limit.const_mul (Jf f 1)
    refine hp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    rw [← rect_G hf hc hT]
    unfold rectInt
    simp only [hV, one_mul, neg_one_mul]
    rfl
  have heq := tendsto_nhds_unique hE hE2
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  simp only [smul_eq_mul] at heq
  linear_combination heq


/-- The central line point 1/2 + i t. -/
def cen (t : ℝ) : ℂ := (1 / 2 : ℂ) + Complex.I * (t : ℂ)

/-- Real part of psi(1/4 + i t/2) minus log pi (the manuscript's real multiplier). -/
def Rt (t : ℝ) : ℝ := (Complex.digamma (cen t / 2)).re - Real.log π

/-- Central-line evenness: J_f(cen(-t)) = J_f(cen t). -/
theorem Jf_cen_even (f : ℝ → ℂ) (t : ℝ) : Jf f (cen (-t)) = Jf f (cen t) := by
  have e : cen (-t) = 1 - cen t := by
    unfold cen
    push_cast
    ring
  rw [e, Jf_symm]

/-- Value of J_f at 1. -/
theorem Jf_one_two {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    2 * Jf f 1 = fhat f (Complex.I / 2) + fhat f (-Complex.I / 2) := by
  have hcont : Continuous f := hf.continuous
  have hcomp : HasCompactSupport (fun x : ℝ => f (-x)) :=
    hc.comp_homeomorph (Homeomorph.neg ℝ)
  -- integrand of fhat(I/2) pulled back by x -> -x
  have hneg : ∫ x : ℝ, f (-x) * Complex.exp ((x : ℂ) * (1 / 2 : ℂ)) =
      fhat f (Complex.I / 2) := by
    unfold fhat
    have h := integral_neg_eq_self
      (fun y : ℝ => f y * Complex.exp ((y : ℂ) * (Complex.I * (Complex.I / 2)))) volume
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    push_cast
    have hx : (x : ℂ) * (1 / 2) = -(x : ℂ) * (Complex.I * (Complex.I / 2)) := by
      linear_combination ((x : ℂ) / 2) * Complex.I_mul_I
    rw [hx]
  have hpos : ∫ x : ℝ, f x * Complex.exp ((x : ℂ) * (1 / 2 : ℂ)) =
      fhat f (-Complex.I / 2) := by
    unfold fhat
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hx : (x : ℂ) * (1 / 2) = (x : ℂ) * (Complex.I * (-Complex.I / 2)) := by
      linear_combination ((x : ℂ) / 2) * Complex.I_mul_I
    rw [hx]
  have hi1 : Integrable (fun x : ℝ => f x * Complex.exp ((x : ℂ) * (1 / 2 : ℂ))) :=
    (hcont.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right
  have hi2 : Integrable (fun x : ℝ => f (-x) * Complex.exp ((x : ℂ) * (1 / 2 : ℂ))) :=
    ((hcont.comp continuous_neg).mul (by fun_prop)).integrable_of_hasCompactSupport hcomp.mul_right
  have hJ : Jf f 1 = ∫ x : ℝ, (1 / 2 : ℂ) * (f x * Complex.exp ((x : ℂ) * (1 / 2 : ℂ)) +
      f (-x) * Complex.exp ((x : ℂ) * (1 / 2 : ℂ))) := by
    unfold Jf fe
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [show ((1 : ℂ) - 1 / 2) * (x : ℂ) = (x : ℂ) * (1 / 2) by ring]
    ring
  rw [hJ, integral_const_mul, integral_add hi1 hi2, ← hpos, ← hneg]
  ring

/-- Central-line identity: J_f(1/2 + i t) = (f^(t) + f^(-t))/2. -/
theorem Jf_cen {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : ℝ) :
    Jf f (cen t) = (fhat f (t : ℂ) + fhat f ((-t : ℝ) : ℂ)) / 2 := by
  have hcont : Continuous f := hf.continuous
  have hcomp : HasCompactSupport (fun x : ℝ => f (-x)) :=
    hc.comp_homeomorph (Homeomorph.neg ℝ)
  have hneg : ∫ x : ℝ, f (-x) * Complex.exp ((x : ℂ) * (Complex.I * (t : ℂ))) =
      fhat f ((-t : ℝ) : ℂ) := by
    unfold fhat
    have h := integral_neg_eq_self
      (fun y : ℝ => f y * Complex.exp ((y : ℂ) * (Complex.I * ((-t : ℝ) : ℂ)))) volume
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    push_cast
    ring_nf
  have hi1 : Integrable (fun x : ℝ => f x * Complex.exp ((x : ℂ) * (Complex.I * (t : ℂ)))) :=
    (hcont.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right
  have hi2 : Integrable (fun x : ℝ => f (-x) * Complex.exp ((x : ℂ) * (Complex.I * (t : ℂ)))) :=
    ((hcont.comp continuous_neg).mul (by fun_prop)).integrable_of_hasCompactSupport hcomp.mul_right
  have hexp : cen t - 1 / 2 = Complex.I * (t : ℂ) := by
    unfold cen
    ring
  have hJ : Jf f (cen t) = ∫ x : ℝ, (1 / 2 : ℂ) *
      (f x * Complex.exp ((x : ℂ) * (Complex.I * (t : ℂ))) +
        f (-x) * Complex.exp ((x : ℂ) * (Complex.I * (t : ℂ)))) := by
    unfold Jf fe
    rw [hexp]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [mul_comm (Complex.I * (t : ℂ)) (x : ℂ)]
    ring
  rw [hJ, integral_const_mul, integral_add hi1 hi2, hneg]
  unfold fhat
  ring

/-- The rational part 1/w + 1/(w-1) is odd on the central line. -/
theorem rat_cen_odd (t : ℝ) :
    (1 / cen t + 1 / (cen t - 1)) + (1 / cen (-t) + 1 / (cen (-t) - 1)) = 0 := by
  have hne : ∀ z : ℂ, (z.re ≠ 0) → z ≠ 0 := fun z hz h => hz (by simp [h])
  have h1 : cen t ≠ 0 := hne _ (by simp [cen])
  have h2 : cen t - 1 ≠ 0 := hne _ (by norm_num [cen])
  have h3 : cen (-t) ≠ 0 := hne _ (by simp [cen])
  have h4 : cen (-t) - 1 ≠ 0 := hne _ (by norm_num [cen])
  have e : cen (-t) = 1 - cen t := by
    unfold cen
    push_cast
    ring
  rw [e] at h3 h4 ⊢
  field_simp
  ring

/-- The gamma part (psi(w/2) - log pi)/2 satisfies a parity relation on the central line. -/
theorem gp_cen_sum (hconj : ∀ s : ℂ, 0 < s.re → Complex.digamma (conj s) = conj (Complex.digamma s))
    (t : ℝ) :
    (Complex.digamma (cen t / 2) - (Real.log π : ℂ)) / 2 +
      (Complex.digamma (cen (-t) / 2) - (Real.log π : ℂ)) / 2 = (Rt t : ℂ) := by
  have hre : 0 < (cen t / 2).re := by
    have e : (cen t / 2).re = 1 / 4 := by norm_num [cen]
    rw [e]
    norm_num
  have hcj : cen (-t) / 2 = conj (cen t / 2) := by
    have e : cen (-t) = conj (cen t) := by
      apply Complex.ext <;> simp [cen]
    rw [e, map_div₀, map_ofNat]
  rw [hcj, hconj _ hre, Rt]
  have hadd := Complex.add_conj (Complex.digamma (cen t / 2))
  push_cast at hadd ⊢
  linear_combination (1 / 2 : ℂ) * hadd

/-- Evenness of the real multiplier Rt. -/
theorem Rt_even (hconj : ∀ s : ℂ, 0 < s.re → Complex.digamma (conj s) = conj (Complex.digamma s))
    (t : ℝ) : Rt (-t) = Rt t := by
  have hre : 0 < (cen t / 2).re := by
    have e : (cen t / 2).re = 1 / 4 := by norm_num [cen]
    rw [e]
    norm_num
  have hcj : cen (-t) / 2 = conj (cen t / 2) := by
    have e : cen (-t) = conj (cen t) := by
      apply Complex.ext <;> simp [cen]
    rw [e, map_div₀, map_ofNat]
  unfold Rt
  rw [hcj, hconj _ hre, Complex.conj_re]

/-- Shorthand: a line integral that splits over a sum of integrable pieces. -/
theorem lineIntegral_add' {F G : ℝ → ℂ} (hF : Integrable F) (hG : Integrable G) :
    lineIntegral (fun t => F t + G t) = lineIntegral F + lineIntegral G := by
  unfold lineIntegral
  rw [integral_add hF hG, add_div]

/-- The central-line integral of J_f * lineArch, expressed through the real multiplier Rt.
Uses integrability of the central integrand (NAMED input `hHc`), the pointwise parity
identities, and the decomposition J_f(cen t) = (f^(t)+f^(-t))/2 with integrability of
f^(t) Rt(t) (NAMED input `hF`). -/
theorem central_integral {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hconj : ∀ s : ℂ, 0 < s.re → Complex.digamma (conj s) = conj (Complex.digamma s))
    (hHc : Integrable (fun t : ℝ => Jf f (cen t) * lineArch (cen t)))
    (hF : Integrable (fun t : ℝ => ((Rt t : ℝ) : ℂ) * fhat f t)) :
    ∫ t : ℝ, Jf f (cen t) * lineArch (cen t) =
      (1 / 2 : ℂ) * ∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f t := by
  set Hc : ℝ → ℂ := fun t => Jf f (cen t) * lineArch (cen t) with hHcdef
  -- Step 1: H(t) + H(-t) = J_f(cen t) * Rt(t)
  have hpt : ∀ t : ℝ, Hc t + Hc (-t) = Jf f (cen t) * ((Rt t : ℝ) : ℂ) := by
    intro t
    simp only [hHcdef]
    rw [Jf_cen_even f t]
    have hsum := gp_cen_sum hconj t
    have hrat := rat_cen_odd t
    unfold lineArch
    linear_combination (Jf f (cen t)) * hsum + (Jf f (cen t)) * hrat
  have hHcneg : Integrable (fun t : ℝ => Hc (-t)) := hHc.comp_neg
  have hsymm : ∫ t : ℝ, Hc (-t) = ∫ t : ℝ, Hc t := integral_neg_eq_self Hc volume
  have hJRt : ∫ t : ℝ, Jf f (cen t) * ((Rt t : ℝ) : ℂ) = 2 * ∫ t : ℝ, Hc t := by
    have this : (fun t : ℝ => Jf f (cen t) * ((Rt t : ℝ) : ℂ)) = fun t : ℝ => Hc t + Hc (-t) := by
      funext t
      exact (hpt t).symm
    rw [this, integral_add hHc hHcneg, hsymm]
    ring
  -- Step 2: J_f(cen t) = (f^(t)+f^(-t))/2 turns the integral into the f^ integral
  have hG : Integrable (fun t : ℝ => ((Rt t : ℝ) : ℂ) * fhat f ((-t : ℝ) : ℂ)) := by
    have h := hF.comp_neg
    refine h.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [Rt_even hconj t]
  -- the second integral equals the first by evenness of Rt
  have hsecond : ∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f ((-t : ℝ) : ℂ) =
      ∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f t := by
    have h := integral_neg_eq_self (fun t : ℝ => ((Rt t : ℝ) : ℂ) * fhat f (t : ℂ)) volume
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [Rt_even hconj t]
  have hpt2 : (fun t : ℝ => Jf f (cen t) * ((Rt t : ℝ) : ℂ)) = fun t : ℝ =>
      (1 / 2 : ℂ) * (((Rt t : ℝ) : ℂ) * fhat f t + ((Rt t : ℝ) : ℂ) * fhat f ((-t : ℝ) : ℂ)) := by
    funext t
    rw [Jf_cen hf hc t]
    ring
  have hsplit : ∫ t : ℝ, Jf f (cen t) * ((Rt t : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ((∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f t) +
        (∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f ((-t : ℝ) : ℂ))) := by
    rw [hpt2, integral_const_mul, integral_add hF hG]
  rw [hsecond] at hsplit
  -- combine: 2 ∫ H = ∫ J Rt = ∫ f^ Rt, so ∫ H = (1/2) ∫ f^ Rt
  have hfin := hJRt
  rw [hsplit] at hfin
  linear_combination (-1 / 2 : ℂ) * hfin

theorem fhat_decay_real {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ t : ℝ, ‖fhat f (t : ℂ)‖ * (1 + |t|) ^ 3 ≤ C := by
  obtain ⟨C, hC⟩ := decay_aux 0 3 f hf hc
  refine ⟨C, fun t => ?_⟩
  have e : fhat f (t : ℂ) = ∫ x : ℝ, f x * Complex.exp ((Complex.I * (t : ℂ)) * (x : ℂ)) := by
    unfold fhat
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [mul_comm (x : ℂ) (Complex.I * (t : ℂ))]
  have hre : |(Complex.I * (t : ℂ)).re| ≤ 0 := by simp
  have hn : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
  have := hC (Complex.I * (t : ℂ)) hre
  rw [hn] at this
  rw [e]
  exact this

theorem Rt_bound (t : ℝ) : |Rt t| ≤ (75 + |Real.log π|) * (1 + |t|) := by
  have hcen : (1 / 2 : ℝ) ≤ (cen t).re ∧ (cen t).re ≤ 2 := by
    have : (cen t).re = 1 / 2 := by simp [cen]
    rw [this]; constructor <;> norm_num
  have h1 := Digamma.digamma_strip_bound (cen t) hcen.1 hcen.2
  have hn : ‖cen t‖ ≤ 1 / 2 + |t| := by
    unfold cen
    refine (norm_add_le _ _).trans ?_
    simp
  have hlog : Real.log (2 + ‖cen t‖) ≤ 1 + ‖cen t‖ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + ‖cen t‖)
    linarith
  have hre : |(Complex.digamma (cen t / 2)).re| ≤ ‖Complex.digamma (cen t / 2)‖ :=
    Complex.abs_re_le_norm _
  unfold Rt
  have ht0 : 0 ≤ |t| := abs_nonneg t
  calc |(Complex.digamma (cen t / 2)).re - Real.log π|
      ≤ |(Complex.digamma (cen t / 2)).re| + |Real.log π| := abs_sub _ _
    _ ≤ 50 * (3 / 2 + |t|) + |Real.log π| := by linarith
    _ ≤ (75 + |Real.log π|) * (1 + |t|) := by
        nlinarith [abs_nonneg (Real.log π)]

theorem Rt_continuous : Continuous Rt := by
  unfold Rt
  refine Continuous.sub ?_ continuous_const
  refine Complex.continuous_re.comp ?_
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  have hre : 0 < (cen t / 2).re := by
    have e : (cen t / 2).re = 1 / 4 := by norm_num [cen]
    rw [e]; norm_num
  have hg : ContinuousAt (fun t : ℝ => cen t / 2) t := by unfold cen; fun_prop
  exact ContinuousAt.comp (g := Complex.digamma) (f := fun t : ℝ => cen t / 2)
    (digamma_continuousAt hre) hg

theorem hF_int {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun t : ℝ => ((Rt t : ℝ) : ℂ) * fhat f t) := by
  obtain ⟨C, hC⟩ := fhat_decay_real hf hc
  set K : ℝ := 75 + |Real.log π| with hK
  have hcont : Continuous (fun t : ℝ => ((Rt t : ℝ) : ℂ) * fhat f (t : ℂ)) :=
    (Complex.continuous_ofReal.comp Rt_continuous).mul (fhat_real_continuous hf.continuous hc)
  have hbound : ∀ t : ℝ, ‖((Rt t : ℝ) : ℂ) * fhat f (t : ℂ)‖ ≤ (K * |C|) * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have hu : (0 : ℝ) < 1 + |t| := by positivity
    have h1 := hC t
    have h2 := Rt_bound t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.rpow_neg (by positivity), Real.rpow_two]
    have h3 : ‖fhat f (t : ℂ)‖ * (1 + |t|) ^ 3 ≤ |C| := h1.trans (le_abs_self C)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hK0 : 0 ≤ K := by positivity
    calc |Rt t| * ‖fhat f (t : ℂ)‖ * (1 + |t|) ^ 2
        ≤ (K * (1 + |t|)) * ‖fhat f (t : ℂ)‖ * (1 + |t|) ^ 2 := by gcongr
      _ = K * (‖fhat f (t : ℂ)‖ * (1 + |t|) ^ 3) := by ring
      _ ≤ K * |C| := by gcongr
  have hint : Integrable (fun t : ℝ => (K * |C|) * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    Integrable.const_mul (integrable_one_add_norm (r := 2) (by norm_num)) _
  exact Integrable.mono' hint hcont.aestronglyMeasurable (ae_of_all _ hbound)

theorem hJline_int {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun t : ℝ => Jf f (line t)) := by
  obtain ⟨C, hC⟩ := Jf_decay hf hc 2 2
  have hcont : Continuous (fun t : ℝ => Jf f (line t)) :=
    (Jf_differentiable hf hc).continuous.comp (by unfold line; fun_prop)
  have hbound : ∀ t : ℝ, ‖Jf f (line t)‖ ≤ |C| * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have hre : |(line t).re| ≤ 2 := by simp [line]
    have h1 := hC (line t) hre
    have him : (line t).im = t := by simp [line]
    rw [him] at h1
    have h1' : (1 + ‖t‖) ^ 2 * ‖Jf f (line t)‖ ≤ C := by simpa [Real.norm_eq_abs] using h1
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have := h1'.trans (le_abs_self C)
    linarith [mul_comm ((1 + ‖t‖) ^ 2) ‖Jf f (line t)‖]
  have hint : Integrable (fun t : ℝ => |C| * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    Integrable.const_mul (integrable_one_add_norm (r := 2) (by norm_num)) _
  exact Integrable.mono' hint hcont.aestronglyMeasurable (ae_of_all _ hbound)

/-- `hshift` of the Haiku draft, now proved. -/
theorem hshift_proof {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    2 * lineIntegral (fun t : ℝ => Jf f (line t) * lineArch (line t)) =
      2 * Jf f 1 + 2 * lineIntegral (fun t : ℝ => Jf f (cen t) * lineArch (cen t)) := by
  have hs := shift_core hf hc
  have e2 : (fun t : ℝ => Jf f (line t) * lineArch (line t)) =
      fun t : ℝ => GG f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    show GG f (line t) = _
    unfold line; congr 1; push_cast; ring
  have e12 : (fun t : ℝ => Jf f (cen t) * lineArch (cen t)) =
      fun t : ℝ => GG f (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    funext t
    show GG f (cen t) = _
    unfold cen; congr 1; push_cast; ring
  rw [e2, e12]
  unfold lineIntegral
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set a := ∫ t : ℝ, GG f (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  set b := ∫ t : ℝ, GG f (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hab : a = b + 2 * π * Jf f 1 := by linear_combination hs
  rw [hab]
  field_simp
  ring

/-- The right-line integral of the logarithmic derivative gives the complete
arithmetic expression for a compact smooth test. -/
theorem arithmetic_identity {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    2 * lineIntegral (fun t : ℝ => Jf f (line t) * logDeriv xi (line t)) =
      fhat f (Complex.I / 2) + fhat f (-Complex.I / 2) +
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f t) -
        (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
          (f (Real.log n) + f (-Real.log n))) := by
  have hEuler := (euler_line_identity f hf hc).2
  have hconj : ∀ s : ℂ, 0 < s.re → Complex.digamma (conj s) = conj (Complex.digamma s) :=
    digamma_conj
  have hJline := hJline_int hf hc
  have hA : Integrable (fun t : ℝ => Jf f (line t) * lineArch (line t)) := by
    have := GG_line_int hf hc 2 (Or.inl rfl)
    refine this.congr (ae_of_all _ fun t => ?_)
    show GG f _ = GG f (line t)
    unfold line; congr 1; push_cast; ring
  have hHc : Integrable (fun t : ℝ => Jf f (cen t) * lineArch (cen t)) := by
    have := GG_line_int hf hc (1 / 2) (Or.inr rfl)
    refine this.congr (ae_of_all _ fun t => ?_)
    show GG f _ = GG f (cen t)
    unfold cen; congr 1; push_cast; ring
  have hF := hF_int hf hc
  have hshift := hshift_proof hf hc
  have hJeuler : Integrable (fun t : ℝ => Jf f (line t) * (-(∑' n : ℕ, eulerTerm n t))) := by
    have h := (line_exchange (fun t => Jf f (line t)) hJline (line_sum 0)).1
    exact h.neg.congr (ae_of_all _ fun t => by simp [mul_neg])
  have e : (fun t : ℝ => Jf f (line t) * logDeriv xi (line t)) =
      fun t : ℝ => Jf f (line t) * lineArch (line t) +
        Jf f (line t) * (-(∑' n : ℕ, eulerTerm n t)) := by
    funext t
    rw [line_log]
    ring
  have hone := Jf_one_two hf hc
  have hcent := central_integral hf hc hconj hHc hF
  rw [e, lineIntegral_add' hA hJeuler]
  have hcentral : 2 * lineIntegral (fun t : ℝ => Jf f (cen t) * lineArch (cen t)) =
      (1 / (2 * (π : ℂ))) * ∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f t := by
    unfold lineIntegral
    rw [hcent]
    field_simp
  linear_combination hshift + hEuler + hcentral + hone

/-- The central-line formula for the actual Xi parameters, using the spectral
contour identity as input. The arithmetic line shift is proved above. -/
theorem explicit_formula_of_contour {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hcontour : (∑' s : Arithmetic.XiZeros, (Arithmetic.XiOrder s : ℂ) * fhat f s) =
      2 * lineIntegral (fun t : ℝ => Jf f (line t) * logDeriv xi (line t))) :
    (∑' s : Arithmetic.XiZeros, (Arithmetic.XiOrder s : ℂ) * fhat f s) =
      fhat f (Complex.I / 2) + fhat f (-Complex.I / 2) +
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f t) -
        (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
          (f (Real.log n) + f (-Real.log n))) :=
  hcontour.trans (arithmetic_identity hf hc)

end HilbertPolya.Spectral.CompactTrace

#print axioms HilbertPolya.Spectral.CompactTrace.arithmetic_identity
#print axioms HilbertPolya.Spectral.CompactTrace.shift_core
#print axioms HilbertPolya.Spectral.CompactTrace.digamma_conj
#print axioms HilbertPolya.Spectral.CompactTrace.hF_int
#print axioms HilbertPolya.Spectral.CompactTrace.explicit_formula_of_contour
