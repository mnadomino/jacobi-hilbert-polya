import Spectral.GammaLine
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Shift the pole-free part of the vertical integral in paper/trace.tex. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology
open scoped Real

/-- Both lines are oriented upwards. The same Gaussian controls the two short
edges of the rectangle and supplies absolute convergence on the long edges. -/
theorem move_line (F : ℂ → ℂ)
    (hd : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ F z)
    (C b : ℝ) (hC : 0 ≤ C) (hb : 0 < b)
    (h : ∀ a : ℝ, a ∈ Set.Icc (1/2 : ℝ) 2 → ∀ t : ℝ,
      ‖F (vertical a t)‖ ≤ C * Real.exp (-b*t^2)) :
    Integrable (fun t => F (vertical 2 t)) ∧
    Integrable (fun t => F (vertical (1/2) t)) ∧
    lineIntegral (fun t => F (vertical 2 t)) =
      lineIntegral (fun t => F (vertical (1/2) t)) := by
  have hab : (1/2 : ℝ) ≤ 2 := by norm_num
  have hi (a : ℝ) (ha : a ∈ Set.Icc (1/2 : ℝ) 2) :
      Integrable (fun t => F (vertical a t)) := by
    have hc : Continuous (fun t => F (vertical a t)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have e : (vertical a t).re = a := by simp [vertical]
      exact (hd _ (ha.1.trans_eq e.symm) (e.trans_le ha.2)).continuousAt.comp
        (f := vertical a) (by unfold vertical; fun_prop)
    refine ((integrable_exp_neg_mul_sq hb).const_mul C).mono hc.aestronglyMeasurable ?_
    filter_upwards with t
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (Real.exp_pos _).le)]
      using h a ha t
  have right := hi 2 ⟨hab, le_rfl⟩
  have left := hi (1/2) ⟨le_rfl, hab⟩
  refine ⟨right, left, ?_⟩
  let H := fun t : ℝ => ∫ a in (1/2 : ℝ)..2, F (vertical a t)
  let V := fun a T : ℝ => ∫ t in -T..T, F (vertical a t)
  have rect (T : ℝ) :
      H (-T) - H T + Complex.I * V 2 T - Complex.I * V (1/2) T = 0 := by
    have eq := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      ⟨1/2, -T⟩ ⟨2, T⟩ (by
        intro z hz
        have hz' : z.re ∈ Set.uIcc (1/2 : ℝ) 2 := hz.1
        rw [Set.uIcc_of_le hab] at hz'
        exact (hd z hz'.1 hz'.2).differentiableWithinAt)
    simpa only [H, V, vertical, mul_comm Complex.I, smul_eq_mul] using eq
  have bound (t : ℝ) : ‖H t‖ ≤ C * Real.exp (-b*t^2) * |2 - 1/2| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro a ha
    rw [Set.uIoc_of_le hab] at ha
    exact h a ⟨ha.1.le, ha.2⟩ t
  have decay : Tendsto (fun T : ℝ => C * Real.exp (-b*T^2) * |2 - 1/2|) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
    simpa only [Function.comp_def, mul_zero, zero_mul] using
      (he.const_mul C).mul_const |2 - 1/2|
  have top : Tendsto H atTop (𝓝 0) := squeeze_zero_norm bound decay
  have bottom : Tendsto (fun T => H (-T)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun T => by simpa only [neg_sq] using bound (-T)) decay
  have vr := intervalIntegral_tendsto_integral right tendsto_neg_atTop_atBot tendsto_id
  have vl := intervalIntegral_tendsto_integral left tendsto_neg_atTop_atBot tendsto_id
  have lim := ((bottom.sub top).add (vr.const_mul Complex.I)).sub (vl.const_mul Complex.I)
  have eq := tendsto_nhds_unique lim
    (tendsto_const_nhds.congr (fun T => (rect T).symm))
  rw [sub_zero, zero_add, sub_eq_zero] at eq
  unfold lineIntegral
  rw [mul_left_cancel₀ Complex.I_ne_zero eq]

#check move_line
#print axioms move_line
end HilbertPolya.Spectral.PrimeBands
