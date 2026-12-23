import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Sign of the pole-subtracted theta kernel in the completed zeta integral.
Mathlib sets the modified kernel to zero at the joining point. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic

open Complex HurwitzZeta Set

private theorem theta_above_one {x : ℝ} (hx : 1 < x) :
    ∃ r : ℝ, 0 ≤ r ∧ (hurwitzEvenFEPair 0).f_modif x = (r : ℂ) := by
  refine ⟨cosKernel 0 x - 1, ?_, ?_⟩
  · have hs := hasSum_nat_cosKernel₀ 0 (zero_lt_one.trans hx)
    simp only [QuotientAddGroup.mk_zero, mul_zero, zero_mul, Real.cos_zero, mul_one] at hs
    rw [← hs.tsum_eq]
    exact tsum_nonneg (fun _ ↦ mul_nonneg zero_le_two (Real.exp_pos _).le)
  · rw [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hx),
      indicator_of_notMem (notMem_Ioo_of_ge hx.le), add_zero]
    simp [hurwitzEvenFEPair, evenKernel_eq_cosKernel_of_zero]

/-- On the Mellin integration domain the modified theta kernel is real and nonnegative. -/
theorem theta_modif_nonneg {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 ≤ r ∧ (hurwitzEvenFEPair 0).f_modif x = (r : ℂ) := by
  rcases lt_trichotomy 1 x with h | h | h
  · exact theta_above_one h
  · subst x
    exact ⟨0, le_rfl, by simp [WeakFEPair.f_modif]⟩
  · have hy : 1 < 1 / x := by rwa [lt_one_div one_pos hx, div_one]
    obtain ⟨r, hr, he⟩ := theta_above_one hy
    have hfe := (hurwitzEvenFEPair 0).hf_modif_FE (1 / x) (one_div_pos.mpr hx)
    change (hurwitzEvenFEPair 0).f_modif (1 / (1 / x)) =
      ((1 : ℂ) * ↑((1 / x) ^ (1 / 2 : ℝ))) • (hurwitzEvenFEPair 0).symm.f_modif (1 / x) at hfe
    rw [one_div_one_div, hurwitzEvenFEPair_zero_symm, he, one_mul, smul_eq_mul,
      ← ofReal_mul] at hfe
    exact ⟨_, mul_nonneg (Real.rpow_pos_of_pos (one_div_pos.mpr hx) _).le hr, hfe⟩

#check theta_modif_nonneg
#print axioms theta_modif_nonneg

end HilbertPolya.Spectral.Arithmetic
