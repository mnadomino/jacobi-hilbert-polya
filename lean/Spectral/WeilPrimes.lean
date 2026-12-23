import Spectral.WeilTest
import Spectral.TraceConvergence

/-! Prime powers in the Weil formula for the translated Gaussian window.
The formula subtracts the sum computed here. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands

/-- The pair `(p,k)` represents the positive exponent `k+1` at both signs. -/
def primeTerm (f : ℝ → ℝ) (z : ℕ × ℕ) : ℝ :=
  if z.1.Prime then
    let u := (z.1 : ℝ) ^ (z.2 + 1)
    Real.log z.1 / Real.sqrt u * (f (Real.log u) + f (-Real.log u))
  else 0

private def forwardIndex : (ℕ ⊕ (ℕ × ℕ)) ≃ (ℕ × ℕ) where
  toFun
    | .inl p => (p, 0)
    | .inr (p, k) => (p, k+1)
  invFun
    | (p, 0) => .inl p
    | (p, k+1) => .inr (p, k)
  left_inv := by rintro (p | ⟨p, k⟩) <;> rfl
  right_inv := by rintro ⟨p, _ | k⟩ <;> rfl

variable {q J : ℕ} {T y : ℝ}

private theorem half_density {u : ℝ} (hu : 0 < u) (a : ℝ) :
    a / Real.sqrt u * (test q J T y (Real.log u) + test q J T y (-Real.log u)) =
      a * Real.exp (-Real.log u) * kernel q J T (Real.log u - y) +
      a * kernel q J T (-Real.log u - y) := by
  have hs : Real.sqrt u = Real.exp (Real.log u / 2) := by
    rw [Real.exp_half, Real.exp_log hu]
  rw [hs, test, test, div_eq_mul_inv, ← Real.exp_neg, neg_div, neg_neg,
    mul_add, mul_assoc a, ← mul_assoc (Real.exp _), ← Real.exp_add,
    ← neg_add, add_halves, mul_assoc a, ← mul_assoc (Real.exp _),
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_assoc a]

private def back (q J : ℕ) (T y : ℝ) (z : ℕ × ℕ) : ℝ :=
  if z.1.Prime then Powers.backward q J T y z.1 z.2 else 0

private theorem back_summable (hq : q.Prime) (hr : Summable (Powers.rest q J T y)) :
    Summable (back q J T y) := by
  have hk (x : ℝ) : 0 ≤ kernel q J T x :=
    intervalIntegral.integral_nonneg_of_forall
      (Real.log_nonneg (by exact_mod_cast hq.pos))
      (fun _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  refine Summable.of_nonneg_of_le ?_ ?_ hr
  · intro z
    unfold back
    split
    · rename_i hp
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.pos)) (hk _)
    · exact le_rfl
  · intro z
    unfold back Powers.rest
    split
    · rename_i hp
      exact le_add_of_nonneg_left (mul_nonneg
        (mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.pos)) (Real.exp_pos _).le) (hk _))
    · exact le_rfl

private theorem front_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primeTerm (test q J T y) (p,k) - back q J T y (p,k) =
      Real.log p * Real.exp (-((k:ℝ)+1)*Real.log p) *
        kernel q J T (((k:ℝ)+1)*Real.log p - y) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  simp only [primeTerm, back, ite_eq_left hp]
  rw [half_density (pow_pos hp0 _), Real.log_pow, Nat.cast_add, Nat.cast_one,
    ← neg_mul, Powers.backward, add_sub_cancel_right]

/-- Regroup the two signs without losing the forward first powers. -/
theorem prime_trace {q J : ℕ} {T : ℝ} (hq : q.Prime) (hT : 0 < T) (y : ℝ) :
    HasSum (primeTerm (test q J T y)) (Powers.trace q J T y) := by
  obtain ⟨hf, hr⟩ := Powers.trace_summable hq J hT y
  have hb := (back_summable hq hr).hasSum
  have front : HasSum (fun z => primeTerm (test q J T y) z - back q J T y z)
      ((∑' p, Powers.first q J T y p) +
        ((∑' z, Powers.rest q J T y z) - ∑' z, back q J T y z)) := by
    apply forwardIndex.hasSum_iff.mp
    apply HasSum.sum
    · refine hf.hasSum.congr_fun fun p => ?_
      change primeTerm _ (p,0) - back _ _ _ _ (p,0) = Powers.first _ _ _ _ p
      by_cases hp : p.Prime
      · rw [front_eq hp, Nat.cast_zero, zero_add, neg_mul, one_mul, Real.exp_neg,
          Real.exp_log (by exact_mod_cast hp.pos : 0 < (p : ℝ)),
          ← div_eq_mul_inv, Powers.first, ite_eq_left hp]
      · simp [primeTerm, back, Powers.first, hp]
    · refine (hr.hasSum.sub hb).congr_fun ?_
      rintro ⟨p,k⟩
      change primeTerm _ (p,k+1) - back _ _ _ _ (p,k+1) =
        Powers.rest _ _ _ _ (p,k) - back _ _ _ _ (p,k)
      by_cases hp : p.Prime
      · have hs : ((↑(k+1) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        rw [front_eq hp, hs]
        simp only [Powers.rest, back, ite_eq_left hp, add_sub_cancel_right, Powers.forward]
      · simp [primeTerm, back, Powers.rest, hp]
  have h := front.add hb
  rw [add_assoc, sub_add_cancel] at h
  exact h.congr_fun fun _ => (sub_add_cancel _ _).symm

#check primeTerm
#check prime_trace
#print axioms primeTerm
#print axioms prime_trace
end HilbertPolya.Spectral.PrimeBands
