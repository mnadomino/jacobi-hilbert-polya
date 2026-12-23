import Spectral.RightLine

/-! The two halves of the vertical test come from one real-space function. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory
open scoped Real

def pairInput (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((f x : ℂ) + f (-x)) * Complex.exp (3/2*(x:ℂ))

private def pieces (f : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  f x * Complex.exp ((x:ℂ) * (Complex.I*s))

private theorem pair_eq (f : ℝ → ℝ) (t x : ℝ) :
    pairInput f x * Complex.exp ((t:ℂ)*Complex.I*x) =
      pieces f (t-(3/2:ℂ)*Complex.I) x + pieces f (-(t-(3/2:ℂ)*Complex.I)) (-x) := by
  rw [pairInput,mul_assoc,← Complex.exp_add,add_mul,pieces,pieces,Complex.ofReal_neg]
  have e : 3/2*(x:ℂ) + t*Complex.I*x = x * (Complex.I*(t-(3/2:ℂ)*Complex.I)) := by
    linear_combination (3/2 * (x:ℂ)) * Complex.I_mul_I
  rw [e,neg_mul,mul_neg,mul_neg,neg_neg]

variable {q J : ℕ} {T : ℝ}

theorem pair_cont (q J : ℕ) (T y : ℝ) : Continuous (pairInput (test q J T y)) := by
  unfold pairInput test
  have := Normal.continuous_kernel q J T
  fun_prop

theorem pair_int (hq : q.Prime) (hT : 0 < T) (J : ℕ) (y : ℝ) :
    Integrable (pairInput (test q J T y)) := by
  let s : ℂ := (↑(0 : ℝ))-(3/2:ℂ)*Complex.I
  refine ((transform_int hq hT J y s).add (transform_int hq hT J y (-s)).comp_neg).congr ?_
  filter_upwards with x
  simpa only [Pi.add_apply,pieces,s,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using
    (pair_eq (test q J T y) 0 x).symm

theorem pair_transform (hq : q.Prime) (hT : 0 < T) (J : ℕ) (y : ℝ) (t : ℝ) :
    (∫ x : ℝ, pairInput (test q J T y) x * Complex.exp ((t:ℂ)*Complex.I*x)) =
      lineTest (test q J T y) t := by
  let s := (t:ℂ)-(3/2:ℂ)*Complex.I
  let f := test q J T y
  have hp : Integrable (pieces f s) := transform_int hq hT J y s
  have hn : Integrable (pieces f (-s)) := transform_int hq hT J y (-s)
  simp_rw [pair_eq]
  rw [integral_add hp hn.comp_neg,integral_neg_eq_self]
  rfl

theorem euler_factor (n : ℕ) (t : ℝ) :
    eulerTerm n t = wave (Real.log n) t *
      ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-2 * (Real.log n:ℂ))) := by
  rw [eulerTerm,line,wave,mul_left_comm,← Complex.exp_add]
  ring_nf

theorem euler_cancel (f : ℝ → ℝ) (n : ℕ) :
    pairInput f (Real.log n) *
      ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-2 * (Real.log n:ℂ))) =
      (mangoldtTerm f n : ℂ) := by
  by_cases h : n = 0
  · simp [h,mangoldtTerm]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have e : Real.sqrt (n:ℝ) = Real.exp (Real.log n / 2) := by
    rw [Real.exp_half,Real.exp_log hp]
  rw [pairInput,mangoldtTerm,e,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_exp,
    Complex.ofReal_add,div_eq_mul_inv _ (Complex.exp _),← Complex.exp_neg]
  rw [mul_mul_mul_comm,← Complex.exp_add]
  push_cast
  ring_nf

#print axioms pair_int
#print axioms pair_transform
#print axioms euler_cancel
end HilbertPolya.Spectral.PrimeBands
