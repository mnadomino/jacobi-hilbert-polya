import Spectral.TruncatedNormal
import Mathlib.Analysis.PSeries

/-! Detection §6.1. Sum the pointwise comparison on the full closed band. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal

def cut (q J l : ℕ) (u : ℝ) (p : ℕ) :=
  if p.Prime then weight p * distributed q (law q J) l (Real.log p - bandTime q J l + u)
  else 0

theorem cut_hasSum {q J l : ℕ} (hq : q.Prime) (hl : 2 ≤ l)
    (hc : CDF q l (law q J l) 1) {u : ℝ} (hu : u ∈ bandDomain q J l) :
    HasSum (cut q J l u) (finiteSum q J l (distributed q (law q J) l) u) := by
  have hprof := hc.profile (J := J) hq hl
  have hs : ∀ p ∉ primes q J l, cut q J l u p = 0 := by
    intro p hp
    unfold cut
    split
    next hprime =>
      have hout : Real.log p - bandTime q J l + u ∉ bandDomain q J l :=
        fun hz => hp (mem_primes.mpr ⟨hprime, prime_bounds hq hprime.pos hu hz⟩)
      rw [distributed, hprof.support _ hout, mul_zero]
    next => rfl
  have he : (∑ p ∈ primes q J l, cut q J l u p) =
      finiteSum q J l (distributed q (law q J) l) u := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [cut, ite_eq_left (mem_primes.mp hp).1]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hs

theorem sum_error_exp {q J l : ℕ} (hq : q.Prime) (hl : 2 ≤ l)
    (hc : CDF q l (law q J l) 1) {u : ℝ} (hu : u ∈ bandDomain q J l)
    (C : ℝ) (h : ∀ p : ℕ, |cut q J l u p - term q J (bandTime q J l) u p| ≤
      C * (1 / (p : ℝ)^2)) :
    Summable (term q J (bandTime q J l) u) ∧
    |finiteSum q J l (distributed q (law q J) l) u - smooth q J (bandTime q J l) u| ≤
      C * ∑' p : ℕ, (1 / (p : ℝ)^2) := by
  have hs := cut_hasSum hq hl hc hu
  have hb := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).hasSum.mul_left C
  have hn (p : ℕ) : ‖cut q J l u p - term q J (bandTime q J l) u p‖ ≤
      C * (1 / (p : ℝ)^2) := by
    rw [Real.norm_eq_abs]
    exact h p
  have hd : Summable (fun p => cut q J l u p - term q J (bandTime q J l) u p) :=
    Summable.of_norm_bounded hb.summable hn
  have ht : Summable (term q J (bandTime q J l) u) :=
    (hs.summable.sub hd).congr fun _ => sub_sub_cancel _ _
  refine ⟨ht, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hs.sub ht.hasSum).norm_le_of_bounded hb hn

#check cut
#check cut_hasSum
#check sum_error_exp
#print axioms cut
#print axioms cut_hasSum
#print axioms sum_error_exp
end HilbertPolya.Spectral.PrimeBands.Normal
