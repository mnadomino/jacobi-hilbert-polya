import Spectral.XiOrders

/-! Growth on the disk used for the Jensen count in the trace argument.
The two analytic inputs concern the pole-subtracted completion only. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic
open Complex

/-- Absorb the two linear factors and the pole correction into three
additional powers of a common upper bound. -/
private theorem xi_le_pow {s : ℂ} {B : ℝ} {n : ℕ} (hB : 2 ≤ B)
    (hs : ‖s‖ ≤ B) (ht : ‖s - 1‖ ≤ B)
    (hz : ‖completedRiemannZeta₀ s‖ ≤ 2 * (B ^ n + 1 / 2)) :
    ‖xi s‖ ≤ B ^ (n + 3) := by
  have hb : 1 ≤ B := by linarith
  have hn : 1 ≤ B ^ n := one_le_pow₀ hb
  have hsq : 1 ≤ B ^ 2 := one_le_pow₀ hb
  have hprod : B ^ 2 ≤ B ^ 2 * B ^ n := le_mul_of_one_le_right (by positivity) hn
  rw [xi, norm_mul, norm_div, norm_one, Complex.norm_two]
  calc
    _ ≤ 1 / 2 * (‖s * (s - 1) * completedRiemannZeta₀ s‖ + ‖(1 : ℂ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 1 / 2 * (B * B * (2 * (B ^ n + 1 / 2)) + 1) := by
      rw [norm_mul, norm_mul, norm_one]
      gcongr
    _ ≤ B ^ 2 * B ^ n * 2 := by linarith only [hprod, hsq]
    _ ≤ B ^ 2 * B ^ n * B := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = B ^ (n + 3) := by rw [pow_add]; ring

/-- Compare the disk with the strip ending at the even integer
`2 * ⌈3 * L⌉₊`, then use the elementary factorial bound. -/
theorem growth_of_bounds
    (theta : ∀ (s : ℂ) (A : ℝ), 1 - A ≤ s.re → s.re ≤ A →
      ‖completedRiemannZeta₀ s‖ ≤ 2 * ‖completedRiemannZeta₀ A‖)
    (even : ∀ n : ℕ, 1 ≤ n →
      ‖completedRiemannZeta₀ (2 * (n : ℂ))‖ ≤ (n.factorial : ℝ) + 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 2 ≤ L → ∀ z : ℂ, ‖z‖ ≤ 5 * L →
      ‖Xi z‖ ≤ Real.exp (C * L * Real.log (2 + L)) := by
  refine ⟨12, by norm_num, ?_⟩
  intro L hL z hz
  let n := ⌈3 * L⌉₊
  let B := (2 + L) ^ 2
  let s : ℂ := 1 / 2 + I * z
  have hn : 3 * L ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : (n : ℝ) < 3 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hB : 6 * L ≤ B := by unfold B; nlinarith [sq_nonneg (L - 1)]
  have hs : ‖s‖ ≤ 1 / 2 + 5 * L := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, Complex.norm_two, norm_mul, norm_I, one_mul]
    exact add_le_add_right hz _
  have ht : ‖s - 1‖ ≤ 6 * L := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  have hlo : 1 - 2 * (n : ℝ) ≤ s.re := by
    have h := re_le_norm (1 - s)
    rw [sub_re, one_re, norm_sub_rev] at h
    linarith
  have hhi : s.re ≤ 2 * (n : ℝ) := by linarith [re_le_norm s]
  have hstrip := theta s (2 * n) hlo hhi
  rw [ofReal_mul, ofReal_ofNat, ofReal_natCast] at hstrip
  have hf : (n.factorial : ℝ) ≤ B ^ n := by
    calc
      _ ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ B ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hcomp : ‖completedRiemannZeta₀ s‖ ≤ 2 * (B ^ n + 1 / 2) :=
    hstrip.trans (by linarith [even n hn1])
  refine (xi_le_pow (by linarith : 2 ≤ B) (by linarith : ‖s‖ ≤ B)
    (ht.trans hB) hcomp).trans ?_
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  unfold B
  rw [Real.log_pow, Real.log_pow]
  push_cast
  have hlog : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith)
  linarith only [mul_le_mul_of_nonneg_right (show (n : ℝ) + 3 ≤ 6 * L by linarith) hlog]

#check growth_of_bounds
#print axioms growth_of_bounds

end HilbertPolya.Spectral.Arithmetic
