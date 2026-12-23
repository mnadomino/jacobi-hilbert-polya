import Spectral.XiOrders
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! The exterior follows from an absolutely convergent convolution.
The real segment uses the Mellin bound and a single real endpoint. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic
open Complex

theorem xi_right {s : ℂ} (hs : 1 < s.re) : xi s ≠ 0 := by
  have hs0 := zero_lt_one.trans hs
  have hn : s ≠ 0 := ne_of_apply_ne re (by simpa using hs0.ne')
  have ho : s ≠ 1 := ne_of_apply_ne re (by simpa using hs.ne')
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  have hz : riemannZeta s ≠ 0 := by
    intro he
    rw [he,zero_mul] at h
    exact zero_ne_one h
  rw [riemannZeta_def_of_ne_zero hn] at hz
  have hc : completedRiemannZeta s ≠ 0 := by
    intro he
    exact hz (by rw [he,zero_div])
  rw [xi_eq_completed hn ho]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) (sub_ne_zero.mpr ho)) hc

theorem Xi_strip : ∀ z ∈ XiZeros, |z.im| ≤ 1/2 := by
  intro z hz
  change xi (1/2+I*z) = 0 at hz
  have h₁ : (1/2+I*z).re ≤ 1 := le_of_not_gt fun h => xi_right h hz
  have h₂ : (1-(1/2+I*z)).re ≤ 1 := le_of_not_gt fun h =>
    xi_right h ((xi_one_sub _).trans hz)
  norm_num [Complex.mul_re,Complex.div_re] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Xi_off_of_bounds
    (theta : ∀ (s : ℂ) (A : ℝ), 1-A ≤ s.re → s.re ≤ A →
      ‖completedRiemannZeta₀ s‖ ≤ 2 * ‖completedRiemannZeta₀ A‖)
    (even : ∀ n : ℕ, 1 ≤ n →
      ‖completedRiemannZeta₀ (2*(n:ℂ))‖ ≤ (n.factorial : ℝ) + 1 / 2) :
    ∀ z ∈ XiZeros, z.re ≠ 0 := by
  intro z hz he
  obtain ⟨hl,hu⟩ := abs_le.mp (Xi_strip z hz)
  let x := 1/2-z.im
  have hx : 0 ≤ x := sub_nonneg.mpr hu
  have hy : x ≤ 1 := by unfold x; linarith
  have e : (1/2+I*z) = (x : ℂ) := by
    apply Complex.ext <;> norm_num [x,he,Complex.div_re,Complex.div_im,sub_eq_add_neg]
  change xi (1/2+I*z) = 0 at hz
  rw [e,xi,mul_eq_zero] at hz
  have h := eq_neg_of_add_eq_zero_left (hz.resolve_left (by norm_num))
  have he' := congrArg norm h
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hy)),norm_neg,
    Complex.ofReal_one,norm_one] at he'
  have hv := theta x 2 (by rw [Complex.ofReal_re]; linarith)
    (by rw [Complex.ofReal_re]; linarith)
  have hw := even 1 le_rfl
  norm_num at hv hw
  have hu' : ‖completedRiemannZeta₀ x‖ ≤ 3 := by linarith
  have hp : -(x*(x-1)) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
  linarith [mul_le_mul hp hu' (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)]

#print axioms xi_right
#print axioms Xi_strip
#print axioms Xi_off_of_bounds
end HilbertPolya.Spectral.Arithmetic
