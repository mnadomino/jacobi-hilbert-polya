import Spectral.CompactEuler
import Spectral.TraceDigamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Trace section 5, step T05.7 (gamma integral and the gamma shift).

Test class: complex-valued smooth compactly supported `f : ℝ → ℂ`.

Let gamPart f w = ((psi(w/2) - log pi)/2) * J_f(w), the gamma part of xi'/xi
on the strip 1/2 <= Re w <= 2 (trace section 5, the term (1/2)(psi(w/2) - log pi)).

No hypothesis: uniform logarithmic growth of psi(w/2) on 1/2 <= Re w <= 2 is proved
(`Digamma.digamma_strip_bound`).

Results:
* `gam_decay`        : (1+|Im w|)^2 |gamPart f w| <= M uniformly on the strip (exact).
* `gam_vertical_int` : for each sigma in [1/2,2], t -> |gamPart f (sigma + i t)| is integrable.
* `gam_edges_tendsto`: the two horizontal edges of the gamma shift vanish as the
                       height H -> infinity (uniform in sigma in [1/2,2]). -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Real
open MeasureTheory Complex Set Filter Topology Interval

namespace HilbertPolya.Spectral.CompactTrace

/-- Gamma part of xi'/xi on the strip, times J_f: ((psi(w/2) - log pi)/2) J_f(w). -/
def gamPart (f : ℝ → ℂ) (w : ℂ) : ℂ :=
  ((Complex.digamma (w / 2) - (Real.log π : ℂ)) / 2) * Jf f w

/-- Continuity of psi on the right half plane (the argument of Mathlib's `Gamma` is
differentiable and nonvanishing there; same argument as pilot `gammaWeight_continuous`). -/
theorem digamma_continuousAt {s : ℂ} (hs : 0 < s.re) : ContinuousAt Complex.digamma s := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    change 0 < z.re at hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m h
    rw [h, Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have h := ho.mem_nhds hs
  exact ((hd.deriv ho).continuousOn.continuousAt h).div (hd.continuousOn.continuousAt h)
    (Complex.Gamma_ne_zero_of_re_pos hs)

/-- Parametric continuity of t -> int h(x) e^{(c+it)x} dx for compactly supported continuous h. -/
theorem param_cont {h : ℝ → ℂ} (hcont : Continuous h) (hc : HasCompactSupport h) (c : ℝ) :
    Continuous (fun t : ℝ => ∫ x : ℝ, h x * Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ))) := by
  refine continuous_of_dominated
    (F := fun (t : ℝ) (x : ℝ) => h x * Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ)))
    (bound := fun x => ‖h x‖ * Real.exp (|c| * |x|))
    (fun t => (hcont.mul (by fun_prop)).aestronglyMeasurable) ?_ ?_ ?_
  · intro t
    refine ae_of_all _ fun x => ?_
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hre : (((c : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ)).re = c * x := by simp
    rw [hre]
    calc c * x ≤ |c * x| := le_abs_self _
      _ = |c| * |x| := abs_mul _ _
  · exact (hcont.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hc.norm.mul_right
  · exact ae_of_all _ fun x => by fun_prop

/-- J_f along a vertical line, written with the real part separated. -/
theorem Jf_param (f : ℝ → ℂ) (σ t : ℝ) :
    Jf f ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∫ x : ℝ, fe f x * Complex.exp ((((σ - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ)) := by
  unfold Jf
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  congr 2
  push_cast
  ring

/-- Uniform bound on the gamma part over the strip 1/2 <= Re w <= 2. -/
theorem gam_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 2 →
      (1 + |w.im|) ^ 2 * ‖gamPart f w‖ ≤ M := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 2 →
      ‖Complex.digamma (w / 2)‖ ≤ C * Real.log (2 + ‖w‖) :=
    ⟨50, fun w h1 h2 => Digamma.digamma_strip_bound w h1 h2⟩
  obtain ⟨C3, hC3⟩ := Jf_decay hf hc 2 3
  set K1 : ℝ := 4 * |C| + |Real.log π| with hK1
  refine ⟨K1 / 2 * |C3|, by positivity, fun w hw1 hw2 => ?_⟩
  have hre2 : |w.re| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hlogpart : ‖(Complex.digamma (w / 2) - (Real.log π : ℂ)) / 2‖ ≤ K1 / 2 * (1 + |w.im|) := by
    have hdig := hC w hw1 hw2
    have hL : Real.log (2 + ‖w‖) ≤ 4 * (1 + |w.im|) := by
      have hpos : (0 : ℝ) < 2 + ‖w‖ := by positivity
      have h1 := Real.log_le_sub_one_of_pos hpos
      have hn : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      have hab : |w.im| ≥ 0 := abs_nonneg _
      linarith
    have hL0 : 0 ≤ Real.log (2 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
    have hdig' : ‖Complex.digamma (w / 2)‖ ≤ |C| * (4 * (1 + |w.im|)) := by
      calc ‖Complex.digamma (w / 2)‖ ≤ C * Real.log (2 + ‖w‖) := hdig
        _ ≤ |C| * Real.log (2 + ‖w‖) := mul_le_mul_of_nonneg_right (le_abs_self C) hL0
        _ ≤ |C| * (4 * (1 + |w.im|)) := mul_le_mul_of_nonneg_left hL (abs_nonneg C)
    have hlog1 : (1 : ℝ) ≤ 1 + |w.im| := by linarith [abs_nonneg w.im]
    calc ‖(Complex.digamma (w / 2) - (Real.log π : ℂ)) / 2‖
        = ‖Complex.digamma (w / 2) - (Real.log π : ℂ)‖ / 2 := by
          rw [norm_div]
          norm_num
      _ ≤ (‖Complex.digamma (w / 2)‖ + |Real.log π|) / 2 := by
          gcongr
          exact (norm_sub_le _ _).trans (by simp)
      _ ≤ (|C| * (4 * (1 + |w.im|)) + |Real.log π|) / 2 := by
          gcongr
      _ ≤ K1 / 2 * (1 + |w.im|) := by
          rw [hK1]
          nlinarith [mul_le_mul_of_nonneg_left hlog1 (abs_nonneg (Real.log π)), abs_nonneg C]
  have hJ := hC3 w hre2
  have hgam : ‖gamPart f w‖ = ‖(Complex.digamma (w / 2) - (Real.log π : ℂ)) / 2‖ * ‖Jf f w‖ := by
    unfold gamPart
    rw [norm_mul]
  rw [hgam]
  have hK1 : 0 ≤ K1 / 2 := by positivity
  calc (1 + |w.im|) ^ 2 * (‖(Complex.digamma (w / 2) - (Real.log π : ℂ)) / 2‖ * ‖Jf f w‖)
      ≤ (K1 / 2 * (1 + |w.im|)) * ((1 + |w.im|) ^ 2 * ‖Jf f w‖) := by
        have hn : 0 ≤ (1 + |w.im|) ^ 2 * ‖Jf f w‖ := by positivity
        calc (1 + |w.im|) ^ 2 * (‖(Complex.digamma (w / 2) - (Real.log π : ℂ)) / 2‖ * ‖Jf f w‖)
            = ‖(Complex.digamma (w / 2) - (Real.log π : ℂ)) / 2‖ * ((1 + |w.im|) ^ 2 * ‖Jf f w‖) := by
              ring
          _ ≤ (K1 / 2 * (1 + |w.im|)) * ((1 + |w.im|) ^ 2 * ‖Jf f w‖) :=
              mul_le_mul_of_nonneg_right hlogpart hn
      _ = (K1 / 2) * ((1 + |w.im|) ^ 3 * ‖Jf f w‖) := by ring
      _ ≤ (K1 / 2) * |C3| := mul_le_mul_of_nonneg_left (hC3 w hre2 |>.trans (le_abs_self C3)) hK1
      _ = K1 / 2 * |C3| := rfl

/-- Vertical integrability: for each sigma in [1/2, 2], t -> |gamPart f (sigma + i t)| is integrable
(T05.7, first claim). -/
theorem gam_vertical_int {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (σ : ℝ) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ => ‖gamPart f ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
  obtain ⟨M, hM0, hM⟩ := gam_decay hf hc
  have hbound : ∀ t : ℝ, ‖gamPart f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have hw := hM ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith) (by simp; linarith)
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [him, ← Real.norm_eq_abs] at hw
    have hp : (0 : ℝ) < (1 + ‖t‖) ^ 2 := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    calc ‖gamPart f ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        = (‖gamPart f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + ‖t‖) ^ 2) * ((1 + ‖t‖) ^ 2)⁻¹ := by
          field_simp
      _ ≤ M * ((1 + ‖t‖) ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hw' : (1 + ‖t‖) ^ 2 * ‖gamPart f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M := by
            linarith [mul_comm ((1 + ‖t‖) ^ 2) ‖gamPart f ((σ : ℂ) + (t : ℂ) * Complex.I)‖]
          linarith [mul_comm ‖gamPart f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ((1 + ‖t‖) ^ 2)]
  have hcont : Continuous (fun t : ℝ => gamPart f ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hJc : Continuous (fun t : ℝ => Jf f ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      have e : (fun t : ℝ => Jf f ((σ : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ =>
          ∫ x : ℝ, fe f x * Complex.exp ((((σ - 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (x : ℂ)) := by
        funext t
        exact Jf_param f σ t
      rw [e]
      exact param_cont (fe_smooth hf).continuous (fe_compact hc) (σ - 1 / 2)
    have hdig : Continuous (fun t : ℝ => Complex.digamma (((σ : ℂ) + (t : ℂ) * Complex.I) / 2)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hre : 0 < (((σ : ℂ) + (t : ℂ) * Complex.I) / 2).re := by
        have e : (((σ : ℂ) + (t : ℂ) * Complex.I) / 2).re = σ / 2 := by simp
        rw [e]
        linarith
      have hg : ContinuousAt (fun t : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) t := by fun_prop
      exact ContinuousAt.comp (g := Complex.digamma)
        (f := fun t : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I) / 2) (digamma_continuousAt hre) hg
    have hfac : Continuous (fun t : ℝ =>
        (Complex.digamma (((σ : ℂ) + (t : ℂ) * Complex.I) / 2) - (Real.log π : ℂ)) / 2) :=
      ((hdig.sub continuous_const).div_const 2)
    unfold gamPart
    exact hfac.mul hJc
  have hint : Integrable (fun t : ℝ => M * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    Integrable.const_mul (integrable_one_add_norm (r := 2) (by norm_num)) M
  exact Integrable.mono' hint hcont.norm.aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [norm_norm]
      exact hbound t)

/-- The horizontal edges of the gamma shift vanish (T05.7, second claim): for the two edges
at heights +H and -H over sigma in [1/2, 2], the integrals of the norm tend to 0 as H -> infinity. -/
theorem gam_edges_tendsto {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Tendsto (fun H : ℝ =>
        (∫ σ in (1 / 2 : ℝ)..2, ‖gamPart f ((σ : ℂ) + (H : ℂ) * Complex.I)‖) +
        (∫ σ in (1 / 2 : ℝ)..2, ‖gamPart f ((σ : ℂ) - (H : ℂ) * Complex.I)‖))
      atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := gam_decay hf hc
  -- pointwise bound on each edge
  have hedge : ∀ H : ℝ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      ‖gamPart f ((σ : ℂ) + (H : ℂ) * Complex.I)‖ ≤ M / (1 + |H|) ^ 2 ∧
      ‖gamPart f ((σ : ℂ) - (H : ℂ) * Complex.I)‖ ≤ M / (1 + |H|) ^ 2 := by
    intro H σ h1 h2
    have hp : (0 : ℝ) < (1 + |H|) ^ 2 := by positivity
    constructor
    · have hw := hM ((σ : ℂ) + (H : ℂ) * Complex.I) (by simp; linarith) (by simp; linarith)
      have him : ((σ : ℂ) + (H : ℂ) * Complex.I).im = H := by simp
      rw [him] at hw
      rw [le_div_iff₀ hp]
      linarith [mul_comm ‖gamPart f ((σ : ℂ) + (H : ℂ) * Complex.I)‖ ((1 + |H|) ^ 2)]
    · have hw := hM ((σ : ℂ) - (H : ℂ) * Complex.I) (by simp; linarith) (by simp; linarith)
      have him : ((σ : ℂ) - (H : ℂ) * Complex.I).im = -H := by simp
      rw [him, abs_neg] at hw
      rw [le_div_iff₀ hp]
      linarith [mul_comm ‖gamPart f ((σ : ℂ) - (H : ℂ) * Complex.I)‖ ((1 + |H|) ^ 2)]
  -- integral bound on each edge
  have hint_bound : ∀ H : ℝ,
      (∫ σ in (1 / 2 : ℝ)..2, ‖gamPart f ((σ : ℂ) + (H : ℂ) * Complex.I)‖) ≤
          3 / 2 * (M / (1 + |H|) ^ 2) ∧
      (∫ σ in (1 / 2 : ℝ)..2, ‖gamPart f ((σ : ℂ) - (H : ℂ) * Complex.I)‖) ≤
          3 / 2 * (M / (1 + |H|) ^ 2) := by
    intro H
    have hp : (0 : ℝ) < (1 + |H|) ^ 2 := by positivity
    constructor
    · have hC := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (1 / 2 : ℝ)) (b := 2) (C := M / (1 + |H|) ^ 2)
        (f := fun σ : ℝ => ‖gamPart f ((σ : ℂ) + (H : ℂ) * Complex.I)‖)
        (fun σ hσ => by
          rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
          rw [Real.norm_eq_abs, abs_norm]
          exact (hedge H σ hσ.1.le hσ.2).1)
      have hnn : 0 ≤ ∫ σ in (1 / 2 : ℝ)..2, ‖gamPart f ((σ : ℂ) + (H : ℂ) * Complex.I)‖ :=
        intervalIntegral.integral_nonneg (by norm_num) (fun σ _ => norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hC
      norm_num at hC ⊢
      linarith
    · have hC := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (1 / 2 : ℝ)) (b := 2) (C := M / (1 + |H|) ^ 2)
        (f := fun σ : ℝ => ‖gamPart f ((σ : ℂ) - (H : ℂ) * Complex.I)‖)
        (fun σ hσ => by
          rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hσ
          rw [Real.norm_eq_abs, abs_norm]
          exact (hedge H σ hσ.1.le hσ.2).2)
      have hnn : 0 ≤ ∫ σ in (1 / 2 : ℝ)..2, ‖gamPart f ((σ : ℂ) - (H : ℂ) * Complex.I)‖ :=
        intervalIntegral.integral_nonneg (by norm_num) (fun σ _ => norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hC
      norm_num at hC ⊢
      linarith
  -- the squeezing bound tends to 0
  have hT : Tendsto (fun H : ℝ => 3 * (M / (1 + |H|) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun H : ℝ => 1 + |H|) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop
    have hd : Tendsto (fun H : ℝ => (1 + |H|) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp h1
    have := (tendsto_const_nhds (x := M)).div_atTop hd
    simpa using this.const_mul 3
  refine squeeze_zero (fun H => add_nonneg
    (intervalIntegral.integral_nonneg (by norm_num) (fun σ _ => norm_nonneg _))
    (intervalIntegral.integral_nonneg (by norm_num) (fun σ _ => norm_nonneg _))) (fun H => ?_) hT
  show _ ≤ 3 * (M / (1 + |H|) ^ 2)
  have h1 := hint_bound H
  linarith [h1.1, h1.2]

end HilbertPolya.Spectral.CompactTrace

#print axioms HilbertPolya.Spectral.CompactTrace.gam_decay
#print axioms HilbertPolya.Spectral.CompactTrace.gam_vertical_int
#print axioms HilbertPolya.Spectral.CompactTrace.gam_edges_tendsto
