import Spectral.ThetaPositive
import Spectral.XiOrders

/-! Vertical-strip bound for the entire part of the completed zeta function.
The endpoint integrals use the same modified kernel as the interior point. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic

open Complex HurwitzZeta Set MeasureTheory

private def thetaTerm (s : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s / 2 - 1) • (hurwitzEvenFEPair 0).f_modif x

private theorem thetaTerm_integrable (s : ℂ) :
    Integrable (thetaTerm s) (volume.restrict (Ioi 0)) :=
  ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1

private theorem theta_integral (s : ℂ) :
    (∫ x in Ioi (0 : ℝ), thetaTerm s x) = 2 * completedRiemannZeta₀ s := by
  rw [show completedRiemannZeta₀ s = (∫ x in Ioi (0 : ℝ), thetaTerm s x) / 2 from rfl]
  ring

private theorem theta_endpoint (a : ℝ) :
    (∫ x in Ioi (0 : ℝ), ‖thetaTerm a x‖) = 2 * ‖completedRiemannZeta₀ a‖ := by
  have h : (∫ x in Ioi (0 : ℝ), thetaTerm a x) =
      ((∫ x in Ioi (0 : ℝ), ‖thetaTerm a x‖) : ℝ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
    obtain ⟨r, hr, he⟩ := theta_modif_nonneg hx
    have hp : (a : ℂ) / 2 - 1 = ↑(a / 2 - 1) := by push_cast; rfl
    rw [thetaTerm, he, hp, smul_eq_mul, ← ofReal_cpow (le_of_lt hx), ← ofReal_mul,
      Complex.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) hr)]
  rw [← Complex.norm_of_nonneg (integral_nonneg (fun x ↦ norm_nonneg (thetaTerm a x))),
    ← h, theta_integral, norm_mul, Complex.norm_two]

private theorem thetaTerm_norm (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖thetaTerm s x‖ = x ^ (s.re / 2 - 1) * ‖(hurwitzEvenFEPair 0).f_modif x‖ := by
  rw [thetaTerm, norm_smul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, div_ofNat_re]

private theorem thetaTerm_le (s : ℂ) (A : ℝ) (hl : 1 - A ≤ s.re) (hu : s.re ≤ A)
    {x : ℝ} (hx : 0 < x) :
    ‖thetaTerm s x‖ ≤ ‖thetaTerm (↑(1 - A : ℝ)) x‖ + ‖thetaTerm A x‖ := by
  rcases le_total x 1 with h | h
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    rw [thetaTerm_norm _ hx, thetaTerm_norm _ hx, ofReal_re]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx h
      (sub_le_sub (div_le_div_of_nonneg_right hl zero_le_two) le_rfl)) (norm_nonneg _)
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    rw [thetaTerm_norm _ hx, thetaTerm_norm _ hx, ofReal_re]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h
      (sub_le_sub (div_le_div_of_nonneg_right hu zero_le_two) le_rfl)) (norm_nonneg _)

/-- The symmetric strip is controlled by twice the value in norm at the right endpoint. -/
theorem theta_bound (s : ℂ) (A : ℝ) (hl : 1 - A ≤ s.re) (hu : s.re ≤ A) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * ‖completedRiemannZeta₀ A‖ := by
  have h₁ := (thetaTerm_integrable (↑(1 - A : ℝ))).norm
  have h₂ := (thetaTerm_integrable A).norm
  have h := norm_integral_le_of_norm_le (f := thetaTerm s) (h₁.add h₂)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ hx ↦ thetaTerm_le s A hl hu hx))
  rw [theta_integral, norm_mul, Complex.norm_two, integral_add' h₁ h₂, theta_endpoint, theta_endpoint,
    ofReal_sub, ofReal_one, completedRiemannZeta₀_one_sub] at h
  linarith

#check theta_bound
#print axioms theta_bound

end HilbertPolya.Spectral.Arithmetic
