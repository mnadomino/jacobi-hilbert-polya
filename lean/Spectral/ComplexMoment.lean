import Spectral.NormalMass
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Complex exponential moments of the real normalized Gaussian. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open MeasureTheory Set
open scoped Real

variable {v : ℝ}

def tilted (v b : ℝ) (a : ℂ) (x : ℝ) : ℂ :=
  ((shape v (x-b) / scale v : ℝ) : ℂ) * Complex.exp (x * a)

private theorem coeff (hv : 0 < v) : (-(1 / (2*(v : ℂ)))).re < 0 := by
  rw [show -(1 / (2*(v : ℂ))) = ((-(1 / (2*v)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]
  exact neg_neg_of_pos (by positivity)

private theorem quad (v b : ℝ) (a : ℂ) (x : ℝ) :
    tilted v b a x =
    Complex.exp (-(1 / (2*(v : ℂ))) * x ^ 2 + (a + b / (v : ℂ)) * x +
      (-(b:ℂ)^2 / (2*v))) / (scale v : ℂ) := by
  unfold tilted shape
  rw [Complex.ofReal_div,div_mul_eq_mul_div,Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem tilted_int (hv : 0 < v) (b : ℝ) (a : ℂ) : Integrable (tilted v b a) := by
  rw [show tilted v b a = _ from funext (quad v b a)]
  exact (integrable_cexp_quadratic' (coeff hv) _ _).div_const _

private theorem normalizer (hv : 0 < v) :
    ((π:ℂ) / -(-(1 / (2*(v : ℂ))))) ^ (1 / 2 : ℂ) = (scale v : ℂ) := by
  have e := integral_cexp_quadratic (coeff hv) 0 0
  simp only [zero_mul,add_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    Complex.exp_zero,mul_one] at e
  rw [← e,← whole hv,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [shape,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem moment (hv : 0 < v) (b : ℝ) (a : ℂ) :
    ∫ x, tilted v b a x = Complex.exp (b * a + v * a^2/2) := by
  have h : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hs : (scale v : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < scale v by unfold scale; positivity).ne'
  simp_rw [quad]
  rw [integral_div,integral_cexp_quadratic (coeff hv),normalizer hv,
    mul_div_cancel_left₀ _ hs]
  congr 1
  field_simp
  ring

theorem norm_tilted (v b : ℝ) (a : ℂ) (x : ℝ) :
    (‖tilted v b a x‖ : ℂ) = tilted v b a.re x := by
  unfold tilted
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by unfold scale shape; positivity),Complex.norm_exp,Complex.ofReal_mul,
    Complex.ofReal_exp,Complex.re_ofReal_mul,Complex.ofReal_mul]

theorem joint (hv : 0 < v) (P y : ℝ) (a : ℂ) :
    Integrable (Function.uncurry (fun x t : ℝ => tilted v (y+t) a x))
      (volume.prod (volume.restrict (Ioc (0:ℝ) P))) := by
  refine (integrable_prod_iff' (Continuous.aestronglyMeasurable ?_)).2
    ⟨Filter.Eventually.of_forall (fun t => tilted_int hv (y+t) a), ?_⟩
  · unfold Function.uncurry tilted shape
    fun_prop
  · change IntegrableOn (fun t : ℝ => ∫ x, ‖tilted v (y+t) a x‖) (Ioc 0 P)
    apply Continuous.integrableOn_Ioc
    have e (t : ℝ) : (∫ x, ‖tilted v (y+t) a x‖) =
        (Complex.exp ((y+t:ℝ) * (a.re:ℂ) + v * (a.re:ℂ)^2/2)).re := by
      rw [← moment hv (y+t) (a.re : ℂ)]
      simp_rw [← norm_tilted]
      rw [integral_complex_ofReal,Complex.ofReal_re]
    simp_rw [e]
    fun_prop

#print axioms moment
#print axioms joint
end HilbertPolya.Spectral.PrimeBands.Normal
