import Spectral.PrimeCells

/-! Supplement S §§2–3. Fix a bend, then fix the step. Work backwards
from D on a finite tree, using a quadratic upper bound outside the half
ball. No uniform convergence in the parameters is required. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

namespace Pressure

/-- The directions include the factor M. The error at the terminal
origin is measured in pressure units. Extend f by zero off the full ball.
The display index may enumerate any cofinal sequence of displays. -/
structure Bend (gain : ℕ → ℝ) (D C ε : ℝ) where
  E : Type
  [group : NormedAddCommGroup E]
  [space : InnerProductSpace ℝ E]
  M : ℕ
  count : 0 < M
  dir : Fin M → E
  center : ∑ i, dir i = 0
  f : ℕ → ℝ → E → ℝ
  K : ℝ
  L : ℝ
  ρ : ℝ
  radius : 0 < ρ
  start : ∀ t, gain t ≤ f t 0 0
  finish : ∀ t x, ‖x‖ ≤ ρ → f t D x ≤ ε + L * ‖x‖
  bounded : ∀ t r, r ∈ Icc 0 D → ∀ x, f t r x ≤ K
  step : ∃ a : ℝ, 0 < a ∧ ∀ α ∈ Ioo (0 : ℝ) a, ∀ r ∈ Icc (0 : ℝ) D,
    ∀ x : E, ‖x‖ ≤ ρ → ∀ η : ℝ, 0 < η → ∀ᶠ t : ℕ in atTop,
      f t r x ≤ (∑ i, f t (r+α) (x + α • dir i)) / (M : ℝ) + α*C + η

attribute [instance] Bend.group Bend.space

variable {gain : ℕ → ℝ} {D C ε : ℝ} (b : Bend gain D C ε)

def Bend.variance : ℝ := (∑ i, ‖b.dir i‖^2) / b.M

theorem Bend.average (x : b.E) (α A B : ℝ) :
    (∑ i, (B + A * ‖x + α • b.dir i‖^2)) / (b.M : ℝ) =
      B + A * ‖x‖^2 + α^2 * (A * b.variance) := by
  have hm : (b.M : ℝ) ≠ 0 := by exact_mod_cast b.count.ne'
  have hsum : (∑ i, inner ℝ x (b.dir i)) = 0 := by
    rw [← inner_sum, b.center, inner_zero_right]
  simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Bend.variance]
  field_simp
  ring

theorem Bend.barrier (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ b.K ≤ A * b.ρ^2 ∧ ∀ y : ℝ, b.L * y ≤ ε + A * y^2 := by
  let A := max (b.K / b.ρ^2) (b.L^2 / (4*ε))
  have h₁ : b.K / b.ρ^2 ≤ A := le_max_left ..
  have h₂ : b.L^2 / (4*ε) ≤ A := le_max_right ..
  have hr := b.radius
  refine ⟨A,le_trans (by positivity) h₂,(div_le_iff₀ (by positivity)).mp h₁,fun y => ?_⟩
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ (sq_nonneg y)))
  field_simp
  nlinarith [sq_nonneg (b.L*y - 2*ε)]

/-- The induction controls each node eventually, separately. The
intersection at a branch is finite, irrespective of the number of steps. -/
theorem Bend.backward (he : 0 < ε) (hc : 0 ≤ C) {A α η : ℝ}
    (ha : 0 ≤ A) (hk : b.K ≤ A * b.ρ^2)
    (hl : ∀ y : ℝ, b.L * y ≤ ε + A * y^2)
    (hα : 0 < α) (hη : 0 < η)
    (step : ∀ r ∈ Icc (0 : ℝ) D, ∀ x : b.E, ‖x‖ ≤ b.ρ →
      ∀ᶠ t : ℕ in atTop, b.f t r x ≤
        (∑ i, b.f t (r+α) (x + α • b.dir i)) / (b.M : ℝ) + α*C + η)
    (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hend : r + n*α = D) (x : b.E) :
    ∀ᶠ t : ℕ in atTop, b.f t r x ≤
      2*ε + n*(α*C + η + α^2*(A*b.variance)) + A*‖x‖^2 := by
  induction n generalizing r x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hend ⊢
    subst r
    refine Eventually.of_forall fun t => ?_
    by_cases h : ‖x‖ ≤ b.ρ
    · linarith [b.finish t x h,hl ‖x‖]
    · have h' := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ b.radius.le (le_of_not_ge h) 2) ha
      linarith [b.bounded t D ⟨hr,le_rfl⟩ x]
  | succ n ih =>
    rw [Nat.cast_succ] at hend ⊢
    have hd : r ≤ D := by rw [← hend]; exact le_add_of_nonneg_right (by positivity)
    by_cases h : ‖x‖ ≤ b.ρ
    · have hi : ∀ᶠ t : ℕ in atTop, ∀ i : Fin b.M, b.f t (r+α) (x + α • b.dir i) ≤
          2*ε + n*(α*C + η + α^2*(A*b.variance)) + A*‖x + α • b.dir i‖^2 :=
        eventually_all.mpr fun i => ih (r+α) (by positivity) (by linarith) _
      filter_upwards [hi,step r ⟨hr,hd⟩ x h] with t ht hs
      apply hs.trans
      have le := div_le_div_of_nonneg_right
        (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)) (Nat.cast_nonneg b.M : (0 : ℝ) ≤ _)
      rw [b.average] at le
      linarith
    · have hv : 0 ≤ b.variance := by unfold Bend.variance; positivity
      have h' := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ b.radius.le (le_of_not_ge h) 2) ha
      refine Eventually.of_forall fun t => (b.bounded t r ⟨hr,hd⟩ x).trans ?_
      exact (hk.trans h').trans (le_add_of_nonneg_left (by positivity))

#print axioms Bend.average
#print axioms Bend.barrier
#print axioms Bend.backward
end Pressure
end HilbertPolya.Spectral.PrimeBands
