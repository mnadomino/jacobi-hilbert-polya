import Spectral.DiskData

/-! Logarithmic derivative after removing a finite symmetric divisor.
Both exterior edges are in a domain where the original function is nonzero. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Arithmetic Complex MeasureTheory

theorem even_reflect (f : ℝ → ℝ) (w : ℂ) : evenTest f (1-w) = evenTest f w := by
  rw [evenTest,evenTest,show (1:ℂ)-w-1/2 = -(w-1/2) by ring,mul_neg,neg_mul,
    neg_neg,mul_neg,add_comm]

theorem full_strip {f : ℝ → ℝ} {C b : ℝ}
    (h : ∀ a : ℝ, a ∈ Set.Icc (1/2:ℝ) 2 → ∀ t : ℝ,
      ‖evenTest f (vertical a t)‖ ≤ C * Real.exp (-b*t^2)) :
    ∀ a : ℝ, a ∈ Set.Icc (-1:ℝ) 2 → ∀ t : ℝ,
      ‖evenTest f (vertical a t)‖ ≤ C * Real.exp (-b*t^2) := by
  intro a ha t
  rcases le_total (1/2) a with he|he
  · exact h a ⟨he,ha.2⟩ t
  have e := h (1-a) ⟨by linarith, by linarith [ha.1]⟩ (-t)
  rw [show vertical (1-a) (-t) = 1 - vertical a t by unfold vertical; push_cast; ring,
    even_reflect,neg_sq] at e
  exact e

theorem principal_reflect (R : ℝ) (w : ℂ) :
    principal R (1-w) = -principal R w := by
  rw [principal,principal,← Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun z _ => flip z) (fun z _ => flip z)
    (fun z hz => (flip_mem z R).mpr hz) (fun z hz => (flip_mem z R).mpr hz)
    (fun z _ => flip_flip z) (fun z _ => flip_flip z) ?_
  intro z _
  rw [flip_order,flip_coord,show 1-w-coord z = -(w-(1-coord z)) by ring,
    div_neg,mul_neg]

theorem principal_norm (R t : ℝ) : ‖principal R (line t)‖ ≤ massR R := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [norm_mul,Complex.norm_natCast,norm_div,norm_one]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  rw [one_div]
  apply inv_le_one_of_one_le₀
  refine le_trans ?_ (re_le_norm _)
  have h := (coord_strip z).2
  norm_num [line]
  linarith

theorem xi_log_reflect (w : ℂ) : logDeriv xi (1-w) = -logDeriv xi w := by
  have h := logDeriv_fun_comp (f := xi) (g := fun z : ℂ => 1-z) (x := w)
    (differentiable_xi _) (by fun_prop)
  rw [show (fun z : ℂ => xi (1-z)) = xi from funext xi_one_sub,
    ((hasDerivAt_id' w).const_sub 1).deriv] at h
  simp only [mul_neg,mul_one] at h
  rw [h,neg_neg]

variable {R : ℝ} {g : ℂ → ℂ}

theorem peeled (hd : Differentiable ℂ g) (fac : ∀ w, xi w = removed R w * g w)
    (w : ℂ) (hw : xi w ≠ 0) : logDeriv g w = logDeriv xi w - principal R w := by
  have hp := hw
  rw [fac] at hp
  have hn := left_ne_zero_of_mul hp
  have hg := right_ne_zero_of_mul hp
  have he : logDeriv (removed R) w = principal R w := by
    have hh : ∀ z ∈ roots R, (w - coord z)^XiOrder z ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hn
    unfold removed
    rw [logDeriv_fun_prod (f := fun z : XiZeros => fun v : ℂ => (v - coord z)^XiOrder z)
      hh (by intros; fun_prop)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [logDeriv_fun_pow (f := fun v : ℂ => v - coord z) (by fun_prop),
      logDeriv_apply,((hasDerivAt_id' w).sub_const (coord z)).deriv]
  have h := logDeriv_mul w hn hg (by unfold removed; fun_prop) (hd w)
  rw [show removed R * g = xi from (funext fac).symm,he] at h
  rw [h,add_sub_cancel_left]

theorem edge_reflect (hd : Differentiable ℂ g) (fac : ∀ w, xi w = removed R w * g w)
    (f : ℝ → ℝ) (t : ℝ) :
    evenTest f (vertical (-1) t) * logDeriv g (vertical (-1) t) =
      -(evenTest f (vertical 2 (-t)) * logDeriv g (vertical 2 (-t))) := by
  have h : xi (vertical 2 (-t)) ≠ 0 := xi_right (by norm_num [vertical])
  rw [show vertical (-1) t = 1 - vertical 2 (-t) by unfold vertical; push_cast; ring,
    even_reflect,peeled hd fac _ (by rw [xi_one_sub]; exact h),peeled hd fac _ h,
    xi_log_reflect,principal_reflect]
  ring

theorem edge_right (hd : Differentiable ℂ g) (fac : ∀ w, xi w = removed R w * g w)
    (f : ℝ → ℝ) (t : ℝ) :
    evenTest f (vertical 2 t) * logDeriv g (vertical 2 t) =
    rightIntegrand f t - lineTest f t * principal R (line t) := by
  rw [even_right,show vertical 2 t = line t by simp [line,vertical],
    peeled hd fac _ (xi_right (by norm_num [line])),mul_sub,rightIntegrand]

#print axioms edge_right
#print axioms edge_reflect
#print axioms principal_norm
#print axioms full_strip
end HilbertPolya.Spectral.PrimeBands
