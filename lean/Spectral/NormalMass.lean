import Spectral.TruncatedNormal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Compare the two normalizations by integrating a wider Gaussian. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open MeasureTheory Set
open scoped Real

variable {v R : ℝ}

def scale (v : ℝ) := Real.sqrt (2 * π * v)
def loss (v R : ℝ) := Real.exp (-(R^2) / (4*v))

theorem shape_int (hv : 0 < v) : Integrable (shape v) := by
  have e : shape v = fun x : ℝ => Real.exp (-(1 / (2*v)) * x ^ 2) := by
    ext x
    unfold shape
    ring_nf
  rw [e]
  exact integrable_exp_neg_mul_sq (by positivity)

theorem whole (hv : 0 < v) : ∫ x, shape v x = scale v := by
  have e : shape v = fun x : ℝ => Real.exp (-(1 / (2*v)) * x ^ 2) := by
    ext x
    unfold shape
    ring_nf
  rw [e,integral_gaussian,scale]
  congr 1
  field_simp

theorem wider (hv : 0 < v) : scale (2*v) ≤ 2 * scale v := by
  unfold scale
  calc
    _ ≤ Real.sqrt (2^2 * (2 * π * v)) := by
      apply Real.sqrt_le_sqrt
      linarith [mul_pos Real.pi_pos hv]
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

theorem outside (hv : 0 < v) (x : ℝ) (hx : R^2 ≤ x^2) :
    shape v x ≤ loss v R * shape (2*v) x := by
  rw [loss,shape,shape,← Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith

theorem mass_error (hv : 1 ≤ v) (hr : 1 ≤ R) :
    0 ≤ scale v - mass v R ∧
    scale v - mass v R ≤ 2 * loss v R * scale v := by
  have hv' : 0 < v := by linarith
  have hm : mass v R = ∫ x, (Icc (-R) R).indicator (shape v) x := by
    rw [mass,intervalIntegral.integral_of_le (by linarith),integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc]
  have h := shape_int hv'
  have h' := h.indicator (measurableSet_Icc (a := -R) (b := R))
  have he : scale v - mass v R =
      ∫ x, shape v x - (Icc (-R) R).indicator (shape v) x := by
    rw [integral_sub h h',hm,whole hv']
  rw [he]
  constructor
  · apply integral_nonneg
    intro x
    simp only [indicator]
    split
    · exact sub_nonneg.mpr le_rfl
    · simpa [shape] using (Real.exp_pos (-(x^2)/(2*v))).le
  calc
    _ ≤ ∫ x, loss v R * shape (2*v) x := by
      apply integral_mono (h.sub h') ((shape_int (show 0 < 2*v by positivity)).const_mul _)
      intro x
      simp only [Pi.sub_apply,indicator]
      split
      · rw [sub_self]
        unfold loss shape
        positivity
      · rename_i hx
        rw [sub_zero]
        apply outside hv'
        simp only [mem_Icc,not_and_or,not_le] at hx
        rcases hx with hx | hx <;> nlinarith
    _ = loss v R * scale (2*v) := by rw [integral_const_mul,whole (by positivity)]
    _ ≤ _ := by
      have hh : 0 ≤ loss v R := (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_left (wider hv') hh]

theorem density_error (hv : 1 ≤ v) (hr : 1 ≤ R) (x : ℝ) :
    |(Icc (-R) R).indicator (shape v) x / mass v R - shape v x / scale v| ≤
      2 * (loss v R * shape (2*v) x) := by
  have hm := retained hv hr
  have hm' : 0 < mass v R := by linarith
  obtain ⟨h₁,h₂⟩ := mass_error hv hr
  have hs : 0 < scale v := by linarith
  have hn : 0 ≤ shape v x := (Real.exp_pos _).le
  have hl : 0 ≤ loss v R := (Real.exp_pos _).le
  by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx]
    have he : shape v x / mass v R - shape v x / scale v =
        (scale v - mass v R) / scale v * (shape v x / mass v R) := by field_simp
    rw [he,abs_of_nonneg (mul_nonneg (div_nonneg h₁ hs.le) (div_nonneg hn hm'.le))]
    have hwide : shape v x ≤ shape (2*v) x := by
      rw [shape,shape,Real.exp_le_exp]
      field_simp
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul ((div_le_iff₀ hs).mpr h₂) ((div_le_self hn hm).trans hwide)
      (div_nonneg hn hm'.le) (by positivity)
  · rw [indicator_of_notMem hx,zero_div,zero_sub,abs_neg,abs_of_nonneg (div_nonneg hn hs.le)]
    have hxx : R^2 ≤ x^2 := by
      simp only [mem_Icc,not_and_or,not_le] at hx
      rcases hx with hx | hx <;> nlinarith
    linarith [div_le_self hn (show 1 ≤ scale v by linarith),outside (by linarith : 0 < v) x hxx]

#print axioms density_error
#print axioms whole
#print axioms mass_error
end HilbertPolya.Spectral.PrimeBands.Normal
