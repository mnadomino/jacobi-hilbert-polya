import Spectral.WeilPrimes
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Reindex the prime contribution in the Weil formula by natural numbers.
The formula subtracts this sum. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands

def mangoldtTerm (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.sqrt n * (f (Real.log n) + f (-Real.log n))

private theorem mangoldt_pow (f : ℝ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mangoldtTerm f (p ^ (k + 1)) = primeTerm f (p, k) := by
  simp only [mangoldtTerm, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, primeTerm, ite_eq_left hp]

/-- The map `(p,k) ↦ p^(k+1)` is a bijection on the nonzero terms, even when
the two test values cancel at some prime powers. -/
theorem mangoldt_hasSum (f : ℝ → ℝ) (r : ℝ) :
    HasSum (mangoldtTerm f) r ↔ HasSum (primeTerm f) r := by
  have prime {p k : ℕ} (h : (p, k) ∈ Function.support (primeTerm f)) : p.Prime := by
    by_contra hp
    exact h (by simp [primeTerm, hp])
  refine hasSum_iff_hasSum_of_ne_zero_bij (fun z => z.val.1 ^ (z.val.2 + 1)) ?_ ?_ ?_
  · rintro ⟨⟨p, k⟩, hp⟩ ⟨⟨q, l⟩, hq⟩ (he : p ^ (k + 1) = q ^ (l + 1))
    have h := congrArg Nat.minFac he
    rw [Nat.pow_minFac (Nat.succ_ne_zero k), Nat.pow_minFac (Nat.succ_ne_zero l),
      (prime hp).minFac_eq, (prime hq).minFac_eq] at h
    subst q
    have hkl := Nat.succ.inj (Nat.pow_right_injective (prime hp).two_le he)
    subst l
    rfl
  · intro n hn
    have hpow : IsPrimePow n := by
      by_contra h
      exact hn (by simp [mangoldtTerm, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
    obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
    rw [Function.mem_support, mangoldt_pow f hp] at hn
    exact ⟨⟨(p, k), hn⟩, rfl⟩
  · rintro ⟨⟨p, k⟩, hp⟩
    exact mangoldt_pow f (prime hp) k

theorem mangoldt_trace {q J : ℕ} {T : ℝ} (hq : q.Prime) (hT : 0 < T) (y : ℝ) :
    HasSum (mangoldtTerm (test q J T y)) (Powers.trace q J T y) :=
  (mangoldt_hasSum _ _).mpr (prime_trace hq hT y)

#check mangoldtTerm
#check mangoldt_hasSum
#check mangoldt_trace
#print axioms mangoldtTerm
#print axioms mangoldt_hasSum
#print axioms mangoldt_trace
end HilbertPolya.Spectral.PrimeBands
