import Spectral.GaussianRemainder

/-!
Detection §6.4, lines 310–345. The companion of s is -conj s in the
original coordinates. Its shifted parameter is the conjugate of α.
The amplitude A_T(δ) is the norm of one term, as in norm_gaussianTerm.
-/

noncomputable section
namespace HilbertPolya.Spectral

open scoped ComplexConjugate Real

variable {m : ℂ → ℕ} {s : ℂ} {v P T δ d D : ℝ}

@[simp] theorem periodMultiplier_conj (P : ℝ) (a : ℂ) :
    periodMultiplier P (conj a) = conj (periodMultiplier P a) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [periodMultiplier_eq (by simpa using ha : conj a ≠ 0), periodMultiplier_eq ha]
  simp only [map_div₀, map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem gaussianTerm_neg_conj (hm : m (-conj s) = m s) (v P T δ : ℝ) :
    gaussianTerm m v P T δ (-conj s) = conj (gaussianTerm m v P T δ s) := by
  simp only [gaussianTerm, hm, detectionAlpha_neg_conj, periodMultiplier_conj,
    map_mul, map_natCast, ← Complex.exp_conj, map_add, Complex.conj_ofReal, map_pow]

/-- The phase is affine in the shift. No choice of argument for the product
or reduction modulo a full turn is required. -/
def gaussianPhase (v P T δ : ℝ) (s : ℂ) : ℝ :=
  let a := detectionAlpha s
  T * (a + ((v / 2 : ℝ) : ℂ) * a ^ 2).im + a.im * δ + (periodMultiplier P a).arg

private theorem re_weighted_exp (h : ℕ) (w z : ℂ) :
    ((h : ℂ) * w * Complex.exp z).re =
      ‖(h : ℂ) * w * Complex.exp z‖ * Real.cos (z.im + w.arg) := by
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp, Real.cos_add,
    mul_assoc (h : ℂ), ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.mul_re,
    Complex.exp_re, Complex.exp_im, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
  ring

/-- The identity holds even at a zero of the multiplier. -/
theorem gaussianTerm_re (m : ℂ → ℕ) (v P T δ : ℝ) (s : ℂ) :
    (gaussianTerm m v P T δ s).re =
      ‖gaussianTerm m v P T δ s‖ * Real.cos (gaussianPhase v P T δ s) := by
  unfold gaussianTerm gaussianPhase
  simp only [re_weighted_exp, Complex.add_im, Complex.im_ofReal_mul,
    mul_comm δ (detectionAlpha s).im]

/-- Both terms before the overall minus sign, with the imaginary part
cancelled. Only equality of the two orders is needed. -/
theorem gaussianPair_eq_cos (hm : m (-conj s) = m s) (v P T δ : ℝ) :
    gaussianTerm m v P T δ s + gaussianTerm m v P T δ (-conj s) =
      ((2 * ‖gaussianTerm m v P T δ s‖ * Real.cos (gaussianPhase v P T δ s) : ℝ) : ℂ) := by
  rw [gaussianTerm_neg_conj hm, Complex.add_conj, gaussianTerm_re, mul_assoc]

/-- On any fixed shift interval the smaller endpoint exponent gives the
exact uniform coefficient, including when the shifted real part is zero. -/
theorem gaussianTerm_amplitude_lower (m : ℂ → ℕ) (v P T : ℝ) (s : ℂ)
    (hδ : δ ∈ Set.Icc d D) :
    (m s : ℝ) * ‖periodMultiplier P (detectionAlpha s)‖ *
        Real.exp (min (d * (detectionAlpha s).re) (D * (detectionAlpha s).re)) *
        Real.exp (gaussianRate v (detectionAlpha s) * T) ≤
      ‖gaussianTerm m v P T δ s‖ := by
  rw [norm_gaussianTerm, mul_assoc _ (Real.exp _) _, ← Real.exp_add,
    add_comm (min _ _), mul_comm (gaussianRate _ _) T]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  rcases le_total 0 (detectionAlpha s).re with h | h
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hδ.1 h)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hδ.2 h)

/-- Choose the coefficient after the period and the interval, before T. -/
theorem gaussianTerm_amplitude_uniform (hm : 0 < m s)
    (hP : periodMultiplier P (detectionAlpha s) ≠ 0) (v d D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ T δ : ℝ, δ ∈ Set.Icc d D →
      c * Real.exp (gaussianRate v (detectionAlpha s) * T) ≤ ‖gaussianTerm m v P T δ s‖ :=
  ⟨_, mul_pos (mul_pos (Nat.cast_pos.mpr hm) (norm_pos_iff.mpr hP)) (Real.exp_pos _),
    fun T _ hδ => gaussianTerm_amplitude_lower m v P T s hδ⟩

/-- The pair is subtracted in the explicit formula. On the negative
cosine set it therefore contributes at least one full amplitude. -/
theorem gaussianPair_gain (hm : m (-conj s) = m s)
    (hcos : Real.cos (gaussianPhase v P T δ s) ≤ -(1 / 2)) :
    ‖gaussianTerm m v P T δ s‖ ≤
      -(gaussianTerm m v P T δ s + gaussianTerm m v P T δ (-conj s)).re := by
  rw [gaussianPair_eq_cos hm, Complex.ofReal_re]
  linarith only [mul_le_mul_of_nonneg_left hcos (norm_nonneg (gaussianTerm m v P T δ s))]

/-- One closed third of each turn, centred at an odd multiple of π. -/
theorem cos_le_neg_half_on_turn {θ : ℝ} (n : ℤ)
    (h : |θ - n * (2 * π) - π| ≤ π / 3) : Real.cos θ ≤ -(1 / 2) := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith only [Real.pi_pos] : π / 3 ≤ π) h
  rw [Real.cos_pi_div_three, Real.cos_abs, Real.cos_sub_pi, Real.cos_sub_int_mul_two_pi] at hc
  linarith only [hc]

/-- Uniform gain on the phase intervals for all real times. The intermediate
norm is retained for comparisons with the other terms at the same rate. -/
theorem gaussianPair_gain_on_turn (hm : m (-conj s) = m s) (hpos : 0 < m s)
    (hP : periodMultiplier P (detectionAlpha s) ≠ 0) (v d D : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ T δ : ℝ, δ ∈ Set.Icc d D → ∀ n : ℤ,
      |gaussianPhase v P T δ s - n * (2 * π) - π| ≤ π / 3 →
      c * Real.exp (gaussianRate v (detectionAlpha s) * T) ≤ ‖gaussianTerm m v P T δ s‖ ∧
        ‖gaussianTerm m v P T δ s‖ ≤
          -(gaussianTerm m v P T δ s + gaussianTerm m v P T δ (-conj s)).re := by
  obtain ⟨c, hc, hl⟩ := gaussianTerm_amplitude_uniform hpos hP v d D
  exact ⟨c, hc, fun T δ hδ n hn =>
    ⟨hl T δ hδ, gaussianPair_gain hm (cos_le_neg_half_on_turn n hn)⟩⟩

#check gaussianPair_eq_cos
#check gaussianTerm_amplitude_uniform
#check gaussianPair_gain
#check gaussianPair_gain_on_turn
#print axioms periodMultiplier_conj
#print axioms gaussianTerm_neg_conj
#print axioms gaussianTerm_re
#print axioms gaussianPair_eq_cos
#print axioms gaussianTerm_amplitude_lower
#print axioms gaussianTerm_amplitude_uniform
#print axioms gaussianPair_gain
#print axioms cos_le_neg_half_on_turn
#print axioms gaussianPair_gain_on_turn

end HilbertPolya.Spectral
