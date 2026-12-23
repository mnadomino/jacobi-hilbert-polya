import Spectral.DiskLogLinear
import Mathlib.Analysis.Complex.Schwarz

/-! A zero-free analytic quotient with vanishing first derivative at the
normalization point has a quadratic logarithmic bound on smaller disks. -/
set_option autoImplicit false
noncomputable section

open Complex Set Metric Asymptotics
open scoped Topology

namespace HilbertPolya.Spectral.PrimeBands

theorem quotient_schwarz {g : ℂ → ℂ} {r B D : ℝ} (hr : 0 < r)
    (hd : Differentiable ℂ g) (hn : ∀ w ∈ ball (0 : ℂ) r, g w ≠ 0)
    (hB : ∀ w ∈ ball (0 : ℂ) r, ‖g w‖ ≤ Real.exp B) (hD : -D ≤ Real.log ‖g 0‖)
    (hBD : 0 ≤ B + D) (hcrit : deriv g 0 = 0) :
    ∃ p : ℂ → ℂ, ∀ w : ℂ, ‖w‖ < r / 2 →
      g w = g 0 * Complex.exp (p w) ∧ ‖p w‖ ≤ 2 * (B + D + 1) * (‖w‖ / (r / 2)) ^ 2 := by
  let U := ball (0 : ℂ) r
  have h0 : (0 : ℂ) ∈ U := mem_ball_self hr
  have ha : DifferentiableOn ℂ (logDeriv g) U := by
    unfold logDeriv
    exact hd.deriv.differentiableOn.div hd.differentiableOn hn
  obtain ⟨p, hp0, hp⟩ := ha.isExactOn_ball.with_val_at 0 0
  let F (w : ℂ) := g w * Complex.exp (-p w)
  have hdF (w : ℂ) (hw : w ∈ U) : HasDerivAt F 0 w := by
    apply ((hd w).hasDerivAt.mul ((hasDerivAt_exp (-p w)).comp w (hp w hw).neg)).congr_deriv
    change deriv g w * Complex.exp (-p w) + g w * (Complex.exp (-p w) * -(deriv g w / g w)) = 0
    field_simp [hn w hw]
    ring
  have he : Set.EqOn F (fun _ => g 0) U := by
    apply isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℂ) (convex_ball (0 : ℂ) r).isPreconnected
      (fun w hw => (hdF w hw).differentiableAt.differentiableWithinAt) (differentiableOn_const (g 0))
      (fun w hw => by rw [(hdF w hw).hasFDerivAt.fderiv, fderiv_fun_const]; simp) h0
    simp [F, hp0]
  have hexp (w : ℂ) (hw : w ∈ U) : g w = g 0 * Complex.exp (p w) := by
    have h := congrArg (fun z : ℂ => z * Complex.exp (p w)) (he hw)
    simpa only [F, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] using h
  have hpd : DifferentiableOn ℂ p U := fun w hw =>
    (hp w hw).differentiableAt.differentiableWithinAt
  let M := B + D + 1
  have hM : 0 < M := by dsimp [M]; linarith
  have hmap : MapsTo p U {z | z.re ≤ M} := by
    intro w hw
    have h := congrArg (fun z : ℂ => Real.log ‖z‖) (hexp w hw)
    rw [norm_mul, norm_exp, Real.log_mul (norm_ne_zero_iff.mpr (hn 0 h0))
      (Real.exp_ne_zero _), Real.log_exp] at h
    have hlog := (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn w hw))).mpr (hB w hw)
    change (p w).re ≤ M
    dsimp [M]
    linarith
  have hsub : ball (0 : ℂ) (r / 2) ⊆ U := ball_subset_ball (by linarith)
  have hball : MapsTo p (ball (0 : ℂ) (r / 2)) (closedBall (p 0) (2 * M)) := by
    intro w hw
    rw [hp0, mem_closedBall, dist_zero_right]
    refine (borelCaratheodory_zero hM hpd hmap hr (hsub hw) hp0).trans ?_
    have hw' := mem_ball_zero_iff.mp hw
    apply (div_le_iff₀ (show 0 < r - ‖w‖ by linarith)).2
    nlinarith [mul_nonneg hM.le (show 0 ≤ r - 2 * ‖w‖ by linarith)]
  have hh : HasDerivAt p 0 0 := by simpa [logDeriv, hcrit] using hp 0 h0
  have ho : (fun w : ℂ => p w - p 0) =o[nhds (0 : ℂ)] (fun w => ‖w - (0 : ℂ)‖ ^ (1 : ℕ)) := by
    simpa using hh.hasFDerivAt.isLittleO.norm_right
  refine ⟨p, fun w hw => ⟨hexp w (hsub (mem_ball_zero_iff.mpr hw)), ?_⟩⟩
  have h := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
    (hpd.mono hsub) hball ho (mem_ball_zero_iff.mpr hw)
  simpa only [hp0, dist_zero_right] using h

#print axioms quotient_schwarz

end HilbertPolya.Spectral.PrimeBands