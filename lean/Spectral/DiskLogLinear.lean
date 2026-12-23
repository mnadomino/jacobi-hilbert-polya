import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A polynomial bound for a zero-free quotient from logarithmic size bounds. -/
set_option autoImplicit false
noncomputable section

open Complex Set Metric

namespace HilbertPolya.Spectral.PrimeBands

private theorem disk_log_primitive {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : Differentiable ℂ g) (hn : ∀ w ∈ ball (0 : ℂ) r, g w ≠ 0) :
    ∃ p : ℂ → ℂ, p 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r, HasDerivAt p (logDeriv g w) w) ∧
      ∀ w ∈ ball (0 : ℂ) r, (p w).re = Real.log ‖g w‖ - Real.log ‖g 0‖ := by
  let U := ball (0 : ℂ) r
  have h0 : (0 : ℂ) ∈ U := mem_ball_self hr
  have hf : DifferentiableOn ℂ (logDeriv g) U := by
    unfold logDeriv
    exact hd.deriv.differentiableOn.div hd.differentiableOn hn
  obtain ⟨p, hp0, hp⟩ := hf.isExactOn_ball.with_val_at 0 0
  let F (w : ℂ) := g w * Complex.exp (-p w)
  have hF (w : ℂ) (hw : w ∈ U) : HasDerivAt F 0 w := by
    apply ((hd w).hasDerivAt.mul ((hasDerivAt_exp (-p w)).comp w (hp w hw).neg)).congr_deriv
    change deriv g w * Complex.exp (-p w) + g w * (Complex.exp (-p w) * -(deriv g w / g w)) = 0
    field_simp [hn w hw]
    ring
  have he : Set.EqOn F (fun _ => g 0) U := by
    apply isOpen_ball.eqOn_of_fderiv_eq (𝕜 := ℂ) (convex_ball (0 : ℂ) r).isPreconnected
      (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt) (differentiableOn_const (g 0))
      (fun w hw => by rw [(hF w hw).hasFDerivAt.fderiv, fderiv_fun_const]; simp) h0
    simp [F, hp0]
  refine ⟨p, hp0, hp, fun w hw => ?_⟩
  have hnorm := congrArg (fun z : ℂ => Real.log ‖z‖) (he hw)
  change Real.log ‖g w * Complex.exp (-p w)‖ = Real.log ‖g 0‖ at hnorm
  rw [norm_mul, norm_exp, Real.log_mul (norm_ne_zero_iff.mpr (hn w hw)) (Real.exp_ne_zero _),
    Real.log_exp, neg_re] at hnorm
  linarith

theorem disk_log_bound_linear (g : ℂ → ℂ) (R B D : ℝ) (hr : 4 ≤ R)
    (hd : Differentiable ℂ g) (hn : ∀ w : ℂ, ‖w‖ ≤ 3 * R → g w ≠ 0)
    (hB : ∀ w : ℂ, ‖w‖ = 5 * R → ‖g w‖ ≤ Real.exp B)
    (hD : -D ≤ Real.log ‖g 0‖) (hBD : 0 ≤ B + D) :
    ∀ w : ℂ, ‖w‖ ≤ 2 * R → ‖logDeriv g w‖ ≤ 10 * (B + D + 1) := by
  have hr3 : 0 < 3 * R := by linarith
  have hr5 : 0 < 5 * R := by linarith
  have hg (z : ℂ) (hz : z ∈ ball (0 : ℂ) (3 * R)) : g z ≠ 0 :=
    hn z (mem_ball_zero_iff.mp hz).le
  obtain ⟨p, hp0, hp, hre⟩ := disk_log_primitive hr3 hd hg
  have hpd : DifferentiableOn ℂ p (ball (0 : ℂ) (3 * R)) :=
    fun z hz => (hp z hz).differentiableAt.differentiableWithinAt
  let M := B + D + 1
  have hm : 0 < M := by dsimp [M]; linarith
  have hmap : Set.MapsTo p (ball (0 : ℂ) (3 * R)) {z | z.re ≤ M} := by
    intro z hz
    have hgz : ‖g z‖ ≤ Real.exp B := by
      apply norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (5 * R))
        isBounded_ball hd.diffContOnCl ?_ (subset_closure ?_)
      · intro y hy
        rw [frontier_ball (0 : ℂ) hr5.ne', mem_sphere, dist_zero_right] at hy
        exact hB y hy
      · apply mem_ball_zero_iff.mpr
        linarith [mem_ball_zero_iff.mp hz]
    change (p z).re ≤ M
    rw [hre z hz]
    have hlog := (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hg z hz))).mpr hgz
    dsimp [M]
    linarith
  have hb (z : ℂ) (hz : ‖z‖ ≤ 5 * R / 2) : ‖p z‖ ≤ 10 * M := by
    have hball : z ∈ ball (0 : ℂ) (3 * R) := mem_ball_zero_iff.mpr (by linarith)
    refine (borelCaratheodory_zero hm hpd hmap hr3 hball hp0).trans ?_
    apply (div_le_iff₀ (show 0 < 3 * R - ‖z‖ by linarith)).2
    nlinarith [mul_nonneg hm.le (show 0 ≤ 5 * R - 2 * ‖z‖ by linarith)]
  intro w hw
  have hdw : DifferentiableOn ℂ p (closedBall w 1) := hpd.mono fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le z w])
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z : ℂ ↦ (1 / (z - w) ^ 2) • p z) (c := w) (R := 1)
    (C := 10 * M) zero_le_one (by
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      rw [norm_smul, norm_div, norm_one, norm_pow, hz, one_pow, div_one, one_mul]
      exact hb z (by linarith [norm_sub_norm_le z w]))
  rw [hdw.deriv_eq_smul_circleIntegral zero_lt_one,
    inv_smul_smul₀ (by simp [Real.pi_ne_zero]), one_mul,
    (hp w (mem_ball_zero_iff.mpr (by linarith))).deriv] at h
  exact h

#print axioms disk_log_bound_linear

end HilbertPolya.Spectral.PrimeBands
