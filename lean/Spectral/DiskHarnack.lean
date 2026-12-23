import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! Bounds for the logarithmic derivative after removal of a finite divisor. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Topology Metric InnerProductSpace

private theorem disk_interior_bound {g : ℂ → ℂ} {R B : ℝ}
    (hr : 4 ≤ R) (hd : Differentiable ℂ g)
    (hB : ∀ w : ℂ, ‖w‖ = 5 * R → ‖g w‖ ≤ Real.exp B)
    (w : ℂ) (hw : ‖w‖ ≤ 3 * R) : ‖g w‖ ≤ Real.exp (B + Real.log 3) := by
  have hw' : w ∈ ball (0 : ℂ) (5 * R) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have h2 : 0 < 2 * R := by linarith
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z : ℂ ↦ (z - w)⁻¹ • g z) (c := 0) (R := 5 * R)
    (C := Real.exp B / (2 * R)) (by linarith) (by
      intro z hz
      rw [mem_sphere, dist_zero_right] at hz
      have hl : 2 * R ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
      rw [norm_smul, norm_inv, ← div_eq_inv_mul]
      exact div_le_div₀ (Real.exp_pos B).le (hB z hz) h2 hl)
  rw [hd.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw'] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3),
    ← mul_div_assoc, div_le_iff₀ h2]
  nlinarith [mul_pos h2 (Real.exp_pos B)]

private theorem disk_deriv_bound {g : ℂ → ℂ} {R M : ℝ}
    (hr : 4 ≤ R) (hd : Differentiable ℂ g)
    (hM : ∀ w : ℂ, ‖w‖ ≤ 3 * R → ‖g w‖ ≤ Real.exp M)
    (w : ℂ) (hw : ‖w‖ ≤ 2 * R) : ‖deriv g w‖ ≤ Real.exp M := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun z : ℂ ↦ (1 / (z - w) ^ 2) • g z) (c := w) (R := 1)
    (C := Real.exp M) zero_le_one (by
      intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      rw [norm_smul, norm_div, norm_one, norm_pow, hz, one_pow, div_one, one_mul]
      exact hM z (by linarith [norm_sub_norm_le z w]))
  rw [DifferentiableOn.deriv_eq_smul_circleIntegral zero_lt_one hd.differentiableOn,
    inv_smul_smul₀ (by simp [Real.pi_ne_zero]), one_mul] at h
  exact h

/- The ratio of the outer and inner radii gives a Poisson kernel bound of five. -/
private theorem disk_harnack {u : ℂ → ℝ} {R : ℝ} (hr : 4 ≤ R)
    (hu : HarmonicOnNhd u (closedBall 0 (3 * R)))
    (hpos : ∀ z : ℂ, ‖z‖ = 3 * R → 0 ≤ u z)
    (w : ℂ) (hw : ‖w‖ ≤ 2 * R) : u w ≤ 5 * u 0 := by
  have h3 : 0 < 3 * R := by linarith
  have hw' : w ∈ ball (0 : ℂ) (3 * R) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hc : ContinuousOn u (sphere 0 (3 * R)) :=
    hu.continuousOn.mono sphere_subset_closedBall
  have hk : ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 w)
      (sphere 0 (3 * R)) := by
    simp only [Function.comp_def, herglotzRieszKernel_def, sub_zero]
    have hne : ∀ z ∈ sphere (0 : ℂ) (3 * R), z - w ≠ 0 := by
      intro z hz
      rw [mem_sphere, dist_zero_right] at hz
      exact sub_ne_zero.mpr (fun e ↦ by rw [e] at hz; linarith)
    fun_prop
  have hav : Real.circleAverage u 0 (3 * R) = u 0 := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    rwa [abs_of_pos h3]
  calc
    u w = Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • u) 0 (3 * R) :=
      (hu.circleAverage_re_herglotzRieszKernel_smul hw').symm
    _ ≤ Real.circleAverage ((5 : ℝ) • u) 0 (3 * R) := by
      apply Real.circleAverage_mono ((hk.smul hc).circleIntegrable h3.le)
        ((hc.const_smul (5 : ℝ)).circleIntegrable h3.le)
      intro z hz
      rw [abs_of_pos h3] at hz
      have hkz := re_herglotzRieszKernel_le hz hw'
      rw [mem_sphere, dist_zero_right] at hz
      change (herglotzRieszKernel 0 w z).re * u z ≤ 5 * u z
      apply mul_le_mul_of_nonneg_right _ (hpos z hz)
      refine hkz.trans ?_
      rw [sub_zero, div_le_iff₀ (by linarith : 0 < 3 * R - ‖w‖)]
      linarith
    _ = 5 * u 0 := by rw [Real.circleAverage_smul, hav, smul_eq_mul]

/-- A bound uniform on the inner closed disk for the logarithmic derivative
of an entire function nonvanishing on the intermediate closed disk. -/
theorem disk_log_bound (g : ℂ → ℂ) (R B D : ℝ) (hr : 4 ≤ R)
    (hd : Differentiable ℂ g) (hn : ∀ w : ℂ, ‖w‖ ≤ 3 * R → g w ≠ 0)
    (hB : ∀ w : ℂ, ‖w‖ = 5 * R → ‖g w‖ ≤ Real.exp B)
    (hD : -D ≤ Real.log ‖g 0‖) :
    ∀ w : ℂ, ‖w‖ ≤ 2 * R → ‖logDeriv g w‖ ≤ Real.exp (5 * (B + Real.log 3 + D)) := by
  let M := B + Real.log 3
  let u : ℂ → ℝ := fun z ↦ M - Real.log ‖g z‖
  have hM := disk_interior_bound hr hd hB
  have hu : HarmonicOnNhd u (closedBall 0 (3 * R)) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (harmonicAt_const M).sub ((hd.analyticAt z).harmonicAt_log_norm (hn z hz))
  have hpos : ∀ z : ℂ, ‖z‖ = 3 * R → 0 ≤ u z := by
    intro z hz
    exact sub_nonneg.mpr ((Real.log_le_iff_le_exp
      (norm_pos_iff.mpr (hn z hz.le))).mpr (hM z hz.le))
  intro w hw
  have h := disk_harnack hr hu hpos w hw
  change M - Real.log ‖g w‖ ≤ 5 * (M - Real.log ‖g 0‖) at h
  have hp : 0 < ‖g w‖ := norm_pos_iff.mpr (hn w (by linarith))
  rw [logDeriv_apply, norm_div]
  calc
    ‖deriv g w‖ / ‖g w‖ ≤ Real.exp M / ‖g w‖ :=
      div_le_div_of_nonneg_right (disk_deriv_bound hr hd hM w hw) hp.le
    _ = Real.exp (M - Real.log ‖g w‖) := by rw [Real.exp_sub, Real.exp_log hp]
    _ ≤ Real.exp (5 * (M + D)) := Real.exp_le_exp.mpr (by linarith)

#check disk_log_bound
#print axioms disk_log_bound

end HilbertPolya.Spectral.PrimeBands
