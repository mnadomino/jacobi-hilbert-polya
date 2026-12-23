import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Prime.Basic

/-!
Detection §6.4. The two primes and the frequency are fixed before any scale.
Taking the absolute value of the imaginary part of each period equation
covers both signs. The zero frequency is evaluated directly.
-/

noncomputable section
namespace HilbertPolya.Spectral

/-- The multiplier in the Gaussian explicit formula, with the positive sign. -/
def periodMultiplier (P : ℝ) (α : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..P, Complex.exp (t * α)

theorem periodMultiplier_integrable (P : ℝ) (α : ℂ) :
    IntervalIntegrable (fun t : ℝ => Complex.exp (t * α)) MeasureTheory.volume 0 P :=
  (Complex.continuous_ofReal.mul continuous_const).cexp.intervalIntegrable _ _

@[simp] theorem periodMultiplier_zero (P : ℝ) : periodMultiplier P 0 = P := by
  simp [periodMultiplier, intervalIntegral.integral_const, Complex.real_smul]

theorem periodMultiplier_eq {α : ℂ} (ha : α ≠ 0) (P : ℝ) :
    periodMultiplier P α = (Complex.exp (P * α) - 1) / α := by
  unfold periodMultiplier
  simp_rw [mul_comm _ α]
  rw [integral_exp_mul_complex ha, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem mul_periodMultiplier (P : ℝ) (α : ℂ) :
    α * periodMultiplier P α = Complex.exp (P * α) - 1 := by
  by_cases h : α = 0
  · simp [h]
  · rw [periodMultiplier_eq h, mul_div_cancel₀ _ h]

theorem periodMultiplier_eq_zero_iff {P : ℝ} (hP : 0 < P) (α : ℂ) :
    periodMultiplier P α = 0 ↔ α ≠ 0 ∧ Complex.exp (P * α) = 1 := by
  by_cases h : α = 0
  · simp [h, hP.ne']
  · rw [periodMultiplier_eq h, div_eq_zero_iff, sub_eq_zero]
    simp [h]

/-- Uniform bound used for the remainder below the maximum in §6.4. -/
theorem norm_periodMultiplier_le {P : ℝ} {α : ℂ} (hP : 0 ≤ P) (ha : α.re ≤ 0) :
    ‖periodMultiplier P α‖ ≤ P := by
  unfold periodMultiplier
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := P) (C := 1) (f := fun t : ℝ => Complex.exp (t * α)) (by
      intro t ht
      rw [Set.uIoc_of_le hP] at ht
      rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1.le ha)
  simpa [abs_of_nonneg hP] using h

/-- A vanished multiplier forces a positive number of full turns in
absolute value. No division by the real part of the frequency is used. -/
theorem periodMultiplier_resonance {P : ℝ} {α : ℂ} (hP : 0 < P)
    (h : periodMultiplier P α = 0) :
    α.re = 0 ∧ α.im ≠ 0 ∧
      ∃ k : ℕ, k ≠ 0 ∧ P * |α.im| = (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨ha, he⟩ := (periodMultiplier_eq_zero_iff hP α).mp h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have hr : P * α.re = 0 := by simpa using congrArg Complex.re hn
  have hi : P * α.im = (n : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hn
  have hr0 := (mul_eq_zero.mp hr).resolve_left hP.ne'
  have hi0 : α.im ≠ 0 := fun h0 => ha (Complex.ext hr0 h0)
  have hk : P * |α.im| = (n.natAbs : ℝ) * (2 * Real.pi) := by
    have h := congrArg abs hi
    rw [abs_mul, abs_of_pos hP, abs_mul, abs_of_pos Real.two_pi_pos] at h
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, h]
  refine ⟨hr0, hi0, n.natAbs, ?_, hk⟩
  intro hz
  rw [hz, Nat.cast_zero, zero_mul] at hk
  exact (mul_pos hP (abs_pos.mpr hi0)).ne' hk

/-- Equal multiples of the two logarithms would give equal prime powers. -/
theorem primeLog_multiples_ne {p q m n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hm : m ≠ 0) :
    (m : ℝ) * Real.log p ≠ (n : ℝ) * Real.log q := by
  intro h
  have he := congrArg Real.exp h
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos),
    Real.exp_log (Nat.cast_pos.mpr hq.pos)] at he
  have hpow : p ^ m = q ^ n := by exact_mod_cast he
  have hd : p ∣ q ^ n := hpow ▸ dvd_pow_self p hm
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

/-- For any one complex frequency the two given prime periods cannot both
annihilate its multiplier. This includes α = 0 and the imaginary axis. -/
theorem twoPeriods {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (α : ℂ) :
    periodMultiplier (Real.log p) α ≠ 0 ∨ periodMultiplier (Real.log q) α ≠ 0 := by
  have hP : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  by_cases h : periodMultiplier (Real.log p) α = 0
  · right
    intro h'
    obtain ⟨_, hi0, i, _, hi⟩ := periodMultiplier_resonance hP h
    obtain ⟨_, _, j, hj0, hj⟩ := periodMultiplier_resonance hQ h'
    apply primeLog_multiples_ne (n := i) hp hq hpq hj0
    apply mul_right_cancel₀ (abs_pos.mpr hi0).ne'
    rw [mul_assoc, mul_assoc, hi, hj, mul_left_comm]
  · exact Or.inl h

/-- Detection §6.4, with the prime selected before any prime-specific scale. -/
theorem twoPeriods_integral {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (α : ℂ) :
    ∃ r : ℕ, (r = p ∨ r = q) ∧ r.Prime ∧
      (∫ t in (0 : ℝ)..Real.log r, Complex.exp (t * α)) ≠ 0 := by
  rcases twoPeriods hp hq hpq α with h | h
  · exact ⟨p, Or.inl rfl, hp, h⟩
  · exact ⟨q, Or.inr rfl, hq, h⟩

#print axioms periodMultiplier_integrable
#print axioms periodMultiplier_zero
#print axioms periodMultiplier_eq
#print axioms mul_periodMultiplier
#print axioms periodMultiplier_eq_zero_iff
#print axioms norm_periodMultiplier_le
#print axioms periodMultiplier_resonance
#print axioms primeLog_multiples_ne
#print axioms twoPeriods
#print axioms twoPeriods_integral

end HilbertPolya.Spectral
