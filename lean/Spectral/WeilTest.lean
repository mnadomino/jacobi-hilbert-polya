import Spectral.PrimeBands

/-! Real tests for the arithmetic formula, using the positive Fourier sign. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory

def test (q J : ℕ) (T y x : ℝ) := Real.exp (-x/2) * kernel q J T (x-y)

def transform (f : ℝ → ℝ) (s : ℂ) :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp (x * (Complex.I * s))

def weightedL1 (f : ℝ → ℝ) := Integrable (fun x => Real.exp |x| * f x)

def admissible (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
  weightedL1 f ∧ weightedL1 (deriv f) ∧ weightedL1 (deriv (deriv f))

#print axioms test
#print axioms transform
#print axioms admissible
end HilbertPolya.Spectral.PrimeBands
