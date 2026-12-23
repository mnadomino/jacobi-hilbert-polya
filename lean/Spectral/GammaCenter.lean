import Spectral.GammaLine

/-! On the central line the odd part of the gamma multiplier cancels
against the even transform. No reality assumption on Xi zeros is used. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Complex Filter Topology
open scoped Real ComplexConjugate

private theorem psi_reflect {w : ℂ} (h : 0 < w.re) :
    digamma (conj w) = conj (digamma w) := by
  have hg : DifferentiableAt ℂ Gamma (conj w) := by
    apply differentiableAt_Gamma
    intro n he
    have e := congrArg re he
    simp only [conj_re,neg_re,natCast_re] at e
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝[≠] w) (𝓝[≠] (conj w)) :=
    continuous_conj.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hu he ↦ hu ((starRingEnd ℂ).injective he))
  have hd := (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).comp ht
  have hp : HasDerivAt Gamma (conj (deriv Gamma (conj w))) w := by
    rw [hasDerivAt_iff_tendsto_slope]
    rw [show slope Gamma w = fun x => (Gamma x - Gamma w) / (x-w)
      from funext (slope_def_field _ _)]
    simpa only [Function.comp_def,slope_def_field,map_div₀,map_sub,conj_conj,Gamma_conj]
      using (continuous_conj.tendsto _).comp hd
  rw [digamma_def,logDeriv_apply,logDeriv_apply,hp.deriv,map_div₀,conj_conj,Gamma_conj]

private theorem center_sum (t : ℝ) :
    gammaLine (vertical (1/2) t) + gammaLine (vertical (1/2) (-t)) =
      (2*(π:ℂ)) * gammaWeight t := by
  let w := 1/4+I*t/2
  have e : vertical (1/2) t / 2 = w := by
    unfold vertical w
    push_cast
    ring
  have e' : vertical (1/2) (-t) / 2 = conj w := by
    unfold vertical w
    simp only [map_add,map_div₀,map_one,map_ofNat,map_mul,conj_I,conj_ofReal]
    push_cast
    ring
  have h : 0 < w.re := by norm_num [w,Complex.div_re]
  rw [gammaLine,gammaLine,e,e',psi_reflect h,gammaWeight]
  change (digamma w - _) / 2 + (conj (digamma w) - _) / 2 =
    _ * (((digamma w).re - Real.log π) / (2*π) : ℝ)
  push_cast
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  have ea := (digamma w).add_conj
  push_cast at ea
  linear_combination ea

private theorem paired (f : ℝ → ℝ) (t : ℝ) :
    gammaProduct f (vertical (1/2) t) + gammaProduct f (vertical (1/2) (-t)) =
      (2*(π:ℂ)) * (archTerm f t + archTerm f (-t)) := by
  have he := center_sum (-t)
  rw [neg_neg,add_comm,center_sum] at he
  have hn : (2*(π:ℂ)) ≠ 0 := by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)
  have e := mul_left_cancel₀ hn he
  simp only [gammaProduct,even_center,ofReal_neg,neg_neg,archTerm,← e]
  rw [add_comm (transform f (-t : ℂ)),← mul_add,center_sum]
  ring

theorem central_integral (f : ℝ → ℝ) (ha : Integrable (archTerm f))
    (hi : Integrable (fun t => gammaProduct f (vertical (1/2) t))) :
    lineIntegral (fun t => gammaProduct f (vertical (1/2) t)) = ∫ t, archTerm f t := by
  have he := congrArg (fun g : ℝ → ℂ => ∫ t, g t) (funext (paired f))
  beta_reduce at he
  rw [integral_add hi hi.comp_neg,
    integral_neg_eq_self (fun t => gammaProduct f (vertical (1/2) t)),integral_const_mul,
    integral_add ha ha.comp_neg,integral_neg_eq_self] at he
  rw [lineIntegral,div_eq_iff (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity))]
  linear_combination he / 2

#print axioms central_integral
end HilbertPolya.Spectral.PrimeBands
