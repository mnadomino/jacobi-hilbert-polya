import Spectral.WeilSpecialization

/-! The upward vertical line Re w = 2. We use twice the even transform. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open scoped Real
open MeasureTheory

def line (t : ℝ) : ℂ := 2 + Complex.I*t
def lineTest (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  transform f (t - (3/2:ℂ)*Complex.I) + transform f (-(t - (3/2:ℂ)*Complex.I))

def wave (x t : ℝ) : ℂ := Complex.exp (-(t:ℂ)*Complex.I*x)
def eulerTerm (n : ℕ) (t : ℝ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-line t * (Real.log n : ℂ))

def lineArch (w : ℂ) : ℂ := 1/w + 1/(w-1) +
  (Complex.digamma (w/2) - (Real.log π : ℂ))/2

def lineIntegral (F : ℝ → ℂ) : ℂ := (∫ t : ℝ, F t) / (2*(π:ℂ))

#print axioms lineTest
#print axioms eulerTerm
#print axioms lineIntegral
end HilbertPolya.Spectral.PrimeBands
