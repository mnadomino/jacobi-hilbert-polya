import Spectral.PrimeCorrection

/-! The cost of replacing log n with log x by telescoping across integer cutoffs. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset ArithmeticFunction
open scoped ArithmeticFunction

private def loss (n : ℕ) (x : ℝ) :=
  ∑ d ∈ Ioc 0 n, Λ d * (Real.log x - Real.log d)

private theorem loss_move {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : (n : ℝ) ≤ x) :
    loss n x ≤ loss n n + 6 * (x - n) := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl := Real.log_le_log hp hx
  have h := Real.log_le_sub_one_of_pos (div_pos (hp.trans_le hx) hp)
  rw [Real.log_div (hp.trans_le hx).ne' hp.ne'] at h
  have hb := mul_le_mul_of_nonneg_right
    (PrimeChebyshev.psi_le_six (show 1 ≤ (n : ℝ) by exact_mod_cast hn)) (sub_nonneg.mpr hl)
  have ht : loss n x = loss n n + psi n * (Real.log x - Real.log n) := by
    simp only [loss, psi, Nat.floor_natCast, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [ht]
  have he := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at he
  linarith

private theorem loss_nat (n : ℕ) : loss n n ≤ 6 * n := by
  induction n with
  | zero => simp [loss]
  | succ n ih =>
    have hs : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
      ext d
      simp only [mem_Ioc, mem_insert]
      omega
    have he : loss (n+1) (n+1 : ℕ) = loss n (n+1 : ℕ) := by
      simp [loss, hs]
    rw [he]
    by_cases hn : n = 0
    · subst n
      norm_num [loss]
    have h := loss_move (Nat.pos_of_ne_zero hn) (show (n : ℝ) ≤ ↑(n+1 : ℕ) by simp)
    linarith

theorem log_shift {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ T Λ Real.log x ∧ T Λ Real.log x ≤ 6 * x := by
  have hx' : 0 < x := by linarith
  have he : T Λ Real.log x = loss ⌊x⌋₊ x := by
    apply sum_congr rfl
    intro n hn
    rw [Real.log_div hx'.ne' (Nat.cast_pos.mpr (mem_Ioc.mp hn).1).ne']
  rw [he]
  constructor
  · refine sum_nonneg fun i hi => mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr ?_)
    exact Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hi).1)
      ((Nat.le_floor_iff hx'.le).mp (mem_Ioc.mp hi).2)
  · have hf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    linarith [loss_move hf (Nat.floor_le hx'.le), loss_nat ⌊x⌋₊]

theorem sum_identity {x : ℝ} (hx : 0 < x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, selbergCoeff n) =
      residual x + x * Real.log x + T Λ id x - T Λ Real.log x := by
  have hp : T Λ (fun _ => 1) = psi := by funext y; simp [T, psi]
  have h := commute Λ (fun _ => 1) hx
  rw [hp, show D (fun _ => 1) = Real.log by funext y; simp [D]] at h
  have ht : T Λ error x = T Λ psi x - T Λ id x := by
    simp [T, error, mul_sub, sum_sub_distrib]
  have he : (∑ n ∈ Ioc 0 ⌊x⌋₊, selbergCoeff n) =
      T (pmul Λ log) (fun _ => 1) x + T (Λ * Λ) (fun _ => 1) x := by
    simp [T, selbergCoeff, ArithmeticFunction.add_apply, sum_add_distrib]
  rw [he, convolution _ _ _ hx.le, hp, residual, ht, D, error]
  rw [D] at h
  linarith

#check log_shift
#check sum_identity
#print axioms log_shift
#print axioms sum_identity
end HilbertPolya.Spectral.PrimeBands.Dilation
