import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Supplement H, finite identities preceding (1). Multiplication of arithmetic
functions is Dirichlet convolution. The product `pmul` is pointwise. -/

set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Pointwise multiplication by log differentiates Dirichlet convolution. -/
theorem pmul_log_convolution (f g : ArithmeticFunction ℝ) :
    (f * g).pmul log = f.pmul log * g + f * g.pmul log := by
  ext n
  simp only [pmul_apply, log_apply, mul_apply, ArithmeticFunction.add_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h₁, h₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr h₁) (Nat.cast_ne_zero.mpr h₂)]
  ring

/-- The Selberg coefficient a(n) of Supplement H. -/
def selbergCoeff : ArithmeticFunction ℝ := pmul Λ log + Λ * Λ

/-- Möbius convolution of the pointwise logarithm square. -/
theorem selberg_identity :
    (μ : ArithmeticFunction ℝ) * log.pmul log = pmul Λ log + Λ * Λ := by
  have h := pmul_log_convolution (ζ : ArithmeticFunction ℝ) Λ
  rw [zeta_mul_vonMangoldt, zeta_pmul] at h
  rw [h, mul_add, ← mul_assoc, moebius_mul_log_eq_vonMangoldt,
    ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul, add_comm]

theorem selbergCoeff_apply (n : ℕ) :
    selbergCoeff n = Λ n * Real.log n +
      ∑ p ∈ n.divisorsAntidiagonal, Λ p.1 * Λ p.2 := rfl

theorem selbergCoeff_nonneg (n : ℕ) : 0 ≤ selbergCoeff n := by
  rw [selbergCoeff_apply]
  exact add_nonneg (mul_nonneg vonMangoldt_nonneg (vonMangoldt_nonneg.trans vonMangoldt_le_log))
    (sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

theorem selberg_convolution_nonneg (n : ℕ) :
    0 ≤ ((μ : ArithmeticFunction ℝ) * log.pmul log) n := by
  rw [selberg_identity]
  exact selbergCoeff_nonneg n

/-- Summing the signed expression first over the second factor, including dm = N. -/
theorem sum_selbergCoeff_moebius (N : ℕ) :
    ∑ n ∈ Ioc 0 N, selbergCoeff n =
      ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ∑ m ∈ Ioc 0 (N / d), (Real.log m) ^ 2 := by
  rw [selbergCoeff, ← selberg_identity, sum_Ioc_mul_eq_sum_sum]
  simp only [intCoe_apply, pmul_apply, log_apply, sq]

/-- Summing the positive expression with the same inclusive cutoff. -/
theorem sum_selbergCoeff_vonMangoldt (N : ℕ) :
    ∑ n ∈ Ioc 0 N, selbergCoeff n =
      (∑ n ∈ Ioc 0 N, Λ n * Real.log n) +
      ∑ d ∈ Ioc 0 N, Λ d * ∑ m ∈ Ioc 0 (N / d), Λ m := by
  simp only [selbergCoeff, ArithmeticFunction.add_apply, pmul_apply, log_apply, sum_add_distrib,
    sum_Ioc_mul_eq_sum_sum]

theorem selberg_double_sum (N : ℕ) :
    (∑ d ∈ Ioc 0 N, (μ d : ℝ) * ∑ m ∈ Ioc 0 (N / d), (Real.log m) ^ 2) =
      (∑ n ∈ Ioc 0 N, Λ n * Real.log n) +
      ∑ d ∈ Ioc 0 N, Λ d * ∑ m ∈ Ioc 0 (N / d), Λ m :=
  (sum_selbergCoeff_moebius N).symm.trans (sum_selbergCoeff_vonMangoldt N)

#print axioms pmul_log_convolution
#print axioms selberg_identity
#print axioms selbergCoeff_apply
#print axioms selbergCoeff_nonneg
#print axioms selberg_convolution_nonneg
#print axioms sum_selbergCoeff_moebius
#print axioms sum_selbergCoeff_vonMangoldt
#print axioms selberg_double_sum

end HilbertPolya.Spectral.PrimeBands
