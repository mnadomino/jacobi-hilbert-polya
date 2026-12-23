import Spectral.RightLine

/-! The gamma part can move to the central line without a pole. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open scoped Real

def vertical (a t : ℝ) : ℂ := a + Complex.I*t

def evenTest (f : ℝ → ℝ) (w : ℂ) : ℂ :=
  transform f (-Complex.I*(w-1/2)) + transform f (Complex.I*(w-1/2))

def gammaLine (w : ℂ) : ℂ :=
  (Complex.digamma (w/2) - (Real.log π : ℂ))/2

def gammaProduct (f : ℝ → ℝ) (w : ℂ) := evenTest f w * gammaLine w

theorem even_right (f : ℝ → ℝ) (t : ℝ) : evenTest f (vertical 2 t) = lineTest f t := by
  have e : Complex.I*(vertical 2 t-1/2) = -((t:ℂ) - (3/2:ℂ)*Complex.I) := by
    unfold vertical
    push_cast
    linear_combination (t:ℂ) * Complex.I_mul_I
  rw [evenTest,neg_mul,e,neg_neg,lineTest]

theorem even_center (f : ℝ → ℝ) (t : ℝ) :
    evenTest f (vertical (1/2) t) = transform f t + transform f (-t) := by
  have e : Complex.I*(vertical (1/2) t-1/2) = -(t:ℂ) := by
    unfold vertical
    push_cast
    linear_combination (t:ℂ) * Complex.I_mul_I
  rw [evenTest,neg_mul,e,neg_neg]

#print axioms even_right
#print axioms even_center
end HilbertPolya.Spectral.PrimeBands
