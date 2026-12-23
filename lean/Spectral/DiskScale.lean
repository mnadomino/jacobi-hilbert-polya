import Spectral.DiskData

/-! Control the finite quotient at the center and on a larger circle.
The radius and order factors are kept until the final Gaussian estimate. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Arithmetic

variable {R : ℝ} {g : ℂ → ℂ}

private theorem product_outer (hr : 4 ≤ R) (w : ℂ) (hw : ‖w‖ = 5*R) :
    1 ≤ ‖removed R w‖ := by
  simp only [removed,norm_prod,norm_pow]
  refine Finset.one_le_prod₀ fun z hz => one_le_pow₀ ?_
  have ha := (mem_roots z R).mp hz
  linarith [coord_norm z,norm_sub_norm_le w (coord z)]

private theorem product_center (hr : 4 ≤ R) :
    ‖removed R 0‖ ≤ Real.exp (massR R * Real.log (5*R)) := by
  let n := ∑ z ∈ roots R, XiOrder z
  have hn : massR R = (n:ℝ) := by simp [massR,n]
  have hp : 0 < R := by linarith
  rw [hn,Real.exp_nat_mul,Real.exp_log (by positivity)]
  unfold n
  rw [← Finset.prod_pow_eq_pow_sum,removed,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun z hz => ?_
  rw [norm_pow,zero_sub,norm_neg]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [(mem_roots z R).mp hz,coord_norm z]) _

theorem quotient_center (hr : 4 ≤ R) (fac : ∀ w, xi w = removed R w * g w) :
    -(Real.log 2 + massR R * Real.log (5*R)) ≤ Real.log ‖g 0‖ := by
  have he := congrArg norm (fac 0)
  rw [xi_zero,norm_div,norm_one,Complex.norm_two,norm_mul] at he
  have hg : 0 < ‖g 0‖ := by
    by_contra! h
    rw [le_antisymm h (norm_nonneg _),mul_zero] at he
    norm_num at he
  rw [Real.le_log_iff_exp_le hg,Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num)]
  apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right (product_center hr) hg.le]

theorem quotient_outer :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 4 ≤ R → ∀ g : ℂ → ℂ,
      (∀ w, xi w = removed R w * g w) → ∀ w : ℂ, ‖w‖ = 5*R →
        ‖g w‖ ≤ Real.exp (C * (2*R) * Real.log (2+2*R)) := by
  obtain ⟨C,hC,h⟩ := growth_of_bounds theta_bound even_bound
  refine ⟨C,hC,fun R hr g fac w hw => ?_⟩
  have he := h (2*R) (by linarith) (parameter w) (by linarith [param_norm w])
  have hx : Xi (parameter w) = xi w := congrArg xi (coord_parameter w)
  rw [hx,fac,norm_mul] at he
  exact (le_mul_of_one_le_left (norm_nonneg _) (product_outer hr w hw)).trans he

#print axioms quotient_center
#print axioms quotient_outer
end HilbertPolya.Spectral.PrimeBands
