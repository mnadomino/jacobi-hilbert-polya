import Spectral.CompactEuler
import Spectral.TraceDigamma
import Spectral.OperatorOrders
import Spectral.GammaWeight

/-! Absolute tails for the compact smooth test class at the actual Xi parameters. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Real
open MeasureTheory Complex Set Filter Topology
open HilbertPolya.Spectral.Arithmetic
open HilbertPolya.Spectral.PrimeBands (gammaWeight gammaWeight_continuous)

namespace HilbertPolya.Spectral.CompactTrace

/-- Continuity of the real-line transform t -> f^(t). -/
theorem fhat_real_continuous {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun t : ℝ => fhat f (t : ℂ)) := by
  unfold fhat
  refine continuous_of_dominated (F := fun (t : ℝ) (x : ℝ) =>
      f x * Complex.exp ((x : ℂ) * (Complex.I * (t : ℂ)))) (bound := fun x => ‖f x‖)
    (fun t => (hf.mul (by fun_prop)).aestronglyMeasurable) ?_
    (hf.norm.integrable_of_hasCompactSupport hc.norm) ?_
  · intro t
    refine ae_of_all _ fun x => ?_
    simp [Complex.norm_exp]
  · exact ae_of_all _ fun x => by fun_prop

/-- Rapid decrease of f^ on the closed strip |Im s| <= 1/2 (T05.3(iii)). -/
theorem fhat_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℕ) :
    ∃ C : ℝ, ∀ s : ℂ, |s.im| ≤ 1 / 2 → ‖fhat f s‖ * (1 + ‖s‖) ^ N ≤ C := by
  obtain ⟨C, hC⟩ := decay_aux (1 / 2) N f hf hc
  refine ⟨C, fun s hs => ?_⟩
  have e : fhat f s = ∫ x : ℝ, f x * Complex.exp ((Complex.I * s) * (x : ℂ)) := by
    unfold fhat
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [mul_comm (x : ℂ) (Complex.I * s)]
  have hre : |(Complex.I * s).re| ≤ 1 / 2 := by
    have e2 : (Complex.I * s).re = -s.im := by simp
    rw [e2, abs_neg]
    exact hs
  have hn : ‖Complex.I * s‖ = ‖s‖ := by simp
  rw [e, ← hn]
  exact hC _ hre

/-- Absolute convergence of the compact-test sum on the actual Xi parameters,
with the analytic order at each parameter. -/
theorem spectral_abs {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Summable (fun s : XiZeros => ‖(XiOrder s : ℂ) * fhat f s‖) ∧
      Summable (fun s : XiZeros => (XiOrder s : ℂ) * fhat f s) := by
  obtain ⟨C, hC⟩ := fhat_decay hf hc 2
  have hcount : Summable (fun s : XiZeros =>
      (XiOrder s : ℝ) / (1 + |s.val.re|) ^ 2) := by
    simpa using Translation.OperatorOrders.summable_re (p := 2) (by norm_num)
  have hbound (s : XiZeros) :
      ‖(XiOrder s : ℂ) * fhat f s‖ ≤
        |C| * ((XiOrder s : ℝ) / (1 + |s.val.re|) ^ 2) := by
    have h1 := hC s (Xi_strip s.val s.property)
    have hpos : 0 < (1 + |s.val.re|) ^ 2 := by positivity
    have h2 : ‖fhat f s‖ ≤ |C| / (1 + |s.val.re|) ^ 2 := by
      rw [le_div_iff₀ hpos]
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (h1.trans (le_abs_self C))
      gcongr
      exact Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_natCast]
    calc (XiOrder s : ℝ) * ‖fhat f s‖
        ≤ (XiOrder s : ℝ) * (|C| / (1 + |s.val.re|) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = |C| * ((XiOrder s : ℝ) / (1 + |s.val.re|) ^ 2) := by ring
  have hnorm : Summable (fun s : XiZeros => ‖(XiOrder s : ℂ) * fhat f s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hcount.mul_left |C|)
  exact ⟨hnorm, hnorm.of_norm⟩

/-- T05.3(v): absolute integrability of the gamma integrand on the central line.
No hypothesis: logarithmic growth of psi(w/2) for 1/2 <= Re w <= 2 is Digamma.digamma_strip_bound. -/
theorem gamma_abs {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun t : ℝ => (gammaWeight t : ℂ) * fhat f (t : ℂ)) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 2 →
      ‖Complex.digamma (w / 2)‖ ≤ C * Real.log (2 + ‖w‖) :=
    ⟨50, fun w h1 h2 => Digamma.digamma_strip_bound w h1 h2⟩
  obtain ⟨C3, hC3⟩ := fhat_decay hf hc 3
  set K : ℝ := (2 * |C| + |Real.log π|) / (2 * π) with hKdef
  have hK : 0 ≤ K := by positivity
  have hgw : ∀ t : ℝ, |gammaWeight t| ≤ K * (1 + ‖t‖) := by
    intro t
    have hw := hC (1 / 2 + Complex.I * (t : ℂ)) (by simp) (by norm_num)
    have hw2 : (1 / 2 + Complex.I * (t : ℂ)) / 2 = 1 / 4 + Complex.I * (t : ℂ) / 2 := by ring
    rw [hw2] at hw
    have hnorm : ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + ‖t‖ := by
      calc ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ :=
            norm_add_le _ _
        _ = 1 / 2 + ‖t‖ := by simp
        _ ≤ 1 + ‖t‖ := by linarith
    have hL : Real.log (2 + ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖) ≤ 2 * (1 + ‖t‖) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖ by
        positivity)
      linarith [norm_nonneg t]
    have hL0 : 0 ≤ Real.log (2 + ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖) :=
      Real.log_nonneg (by linarith [norm_nonneg ((1 / 2 : ℂ) + Complex.I * (t : ℂ))])
    have hdig : ‖Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)‖ ≤ |C| * (2 * (1 + ‖t‖)) := by
      calc ‖Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)‖
          ≤ C * Real.log (2 + ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖) := hw
        _ ≤ |C| * Real.log (2 + ‖(1 / 2 : ℂ) + Complex.I * (t : ℂ)‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hL0
        _ ≤ |C| * (2 * (1 + ‖t‖)) := mul_le_mul_of_nonneg_left hL (abs_nonneg C)
    have hre : |(Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re - Real.log π| ≤
        (2 * |C| + |Real.log π|) * (1 + ‖t‖) := by
      have h1t : (1 : ℝ) ≤ 1 + ‖t‖ := by linarith [norm_nonneg t]
      calc |(Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re - Real.log π|
          ≤ |(Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re| + |Real.log π| :=
            abs_sub _ _
        _ ≤ ‖Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)‖ + |Real.log π| := by
            linarith [Complex.abs_re_le_norm (Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2))]
        _ ≤ |C| * (2 * (1 + ‖t‖)) + |Real.log π| := by linarith [hdig]
        _ ≤ (2 * |C| + |Real.log π|) * (1 + ‖t‖) := by
            nlinarith [mul_le_mul_of_nonneg_left h1t (abs_nonneg (Real.log π)), abs_nonneg C]
    have hpi : (0 : ℝ) < 2 * π := by positivity
    calc |gammaWeight t|
        = |(Complex.digamma (1 / 4 + Complex.I * (t : ℂ) / 2)).re - Real.log π| / (2 * π) := by
          unfold gammaWeight
          rw [abs_div, abs_of_pos hpi]
      _ ≤ (2 * |C| + |Real.log π|) * (1 + ‖t‖) / (2 * π) :=
          div_le_div_of_nonneg_right hre hpi.le
      _ = K * (1 + ‖t‖) := by rw [hKdef]; ring
  have hint : Integrable (fun t : ℝ => K * C3 * (1 + ‖t‖) ^ (-(2 : ℝ))) := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    norm_num
  have key : ∀ t : ℝ, ‖(gammaWeight t : ℂ) * fhat f (t : ℂ)‖ ≤
      K * C3 * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have hp : (0 : ℝ) < 1 + ‖t‖ := by positivity
    have hfh : ‖fhat f (t : ℂ)‖ * (1 + ‖t‖) ^ 3 ≤ C3 := by
      have h := hC3 (t : ℂ) (by simp)
      rwa [Complex.norm_real] at h
    have hg := hgw t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg hp.le, Real.rpow_two]
    have h1 : |gammaWeight t| * ‖fhat f (t : ℂ)‖ * (1 + ‖t‖) ^ 2 ≤ K * C3 := by
      calc |gammaWeight t| * ‖fhat f (t : ℂ)‖ * (1 + ‖t‖) ^ 2
          ≤ (K * (1 + ‖t‖)) * ‖fhat f (t : ℂ)‖ * (1 + ‖t‖) ^ 2 := by
            gcongr
        _ = K * (‖fhat f (t : ℂ)‖ * (1 + ‖t‖) ^ 3) := by ring
        _ ≤ K * C3 := mul_le_mul_of_nonneg_left hfh hK
    calc |gammaWeight t| * ‖fhat f (t : ℂ)‖
        = (|gammaWeight t| * ‖fhat f (t : ℂ)‖ * (1 + ‖t‖) ^ 2) * ((1 + ‖t‖) ^ 2)⁻¹ := by
          field_simp
      _ ≤ (K * C3) * ((1 + ‖t‖) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K * C3 * ((1 + ‖t‖) ^ 2)⁻¹ := rfl
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (gammaWeight t : ℂ) * fhat f (t : ℂ)) volume :=
    ((Complex.continuous_ofReal.comp gammaWeight_continuous).mul
      (fhat_real_continuous hf.continuous hc)).aestronglyMeasurable
  exact Integrable.mono' hint hmeas (ae_of_all _ key)

end HilbertPolya.Spectral.CompactTrace

#print axioms HilbertPolya.Spectral.CompactTrace.fhat_decay
#print axioms HilbertPolya.Spectral.CompactTrace.spectral_abs
#print axioms HilbertPolya.Spectral.CompactTrace.gamma_abs
