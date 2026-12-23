import Spectral.NormalMass
import Spectral.ClippedIntegral
import Spectral.TailExponent

/-! Uniform whole-line comparison at every prime, before summation. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open MeasureTheory Set Filter

theorem weight_le_one {p : ℕ} (hp : p.Prime) : |weight p| ≤ 1 := by
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have h' : 0 < (p : ℝ) := by linarith
  have hn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hsq : (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_right hn (inv_le_one_of_one_le₀ h)
  have hlog := Real.log_nonneg h
  rw [weight,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hsq) hlog)]
  calc
    _ ≤ (p : ℝ)⁻¹ * p := mul_le_mul (sub_le_self _ (sq_nonneg _))
      ((Real.log_le_sub_one_of_pos h').trans (by linarith)) hlog hn
    _ = 1 := inv_mul_cancel₀ h'.ne'

theorem window_error {q J l : ℕ} (hq : q.Prime) (hv : 1 ≤ variance q J l)
    (hr : 1 ≤ radius q l) (x B : ℝ)
    (h : ∀ y ∈ Icc (0 : ℝ) (Real.log q),
      loss (variance q J l) (radius q l) * shape (2 * variance q J l) (x-y) ≤ B) :
    |distributed q (law q J) l x - kernel q J (bandTime q J l) x| ≤
      2 * B * Real.log q := by
  have hP : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  let v := variance q J l
  let R := radius q l
  change |primitive v R x - primitive v R (x - Real.log q) -
    (∫ y in (0:ℝ)..Real.log q, shape v (x-y) / scale v)| ≤ _
  have hf : Continuous (fun y => shape v (x-y) / scale v) :=
    ((continuous v).comp (continuous_const.sub continuous_id)).div_const _
  rw [window hr hP,← intervalIntegral.integral_sub (window_int v R x _) (hf.intervalIntegrable _ _)]
  have hb : ∀ y ∈ uIoc (0 : ℝ) (Real.log q),
      ‖(Icc (-R) R).indicator (shape v) (x-y) / mass v R - shape v (x-y) / scale v‖ ≤
      2 * B := by
    rw [uIoc_of_le hP]
    intro y hy
    rw [Real.norm_eq_abs]
    exact (density_error hv hr _).trans
      (mul_le_mul_of_nonneg_left (h y ⟨hy.1.le,hy.2⟩) (by norm_num))
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hP] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem weighted_error {q J : ℕ} (hq : q.Prime) (hJ : 100000 ≤ J) :
    ∀ᶠ l : ℕ in atTop, 2 ≤ l ∧ ∀ u ∈ bandDomain q J l, ∀ p : ℕ, p.Prime →
      |weight p * distributed q (law q J) l (Real.log p - bandTime q J l + u) -
       weight p * kernel q J (bandTime q J l) (Real.log p - bandTime q J l + u)| ≤
        (2 * Real.log q * Real.exp (-(bandTime q J l))) * (1 / (p:ℝ)^2) := by
  filter_upwards [tail_exp hq hJ] with l he
  obtain ⟨hv,hr,hl,hd⟩ := he
  refine ⟨hl, fun u hu p hp => ?_⟩
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one hp)).trans
    ((window_error hq hv hr _ _ (hd u hu p hp)).trans (by exact le_of_eq (by ring)))

#print axioms weight_le_one
#print axioms window_error
#print axioms weighted_error
end HilbertPolya.Spectral.PrimeBands.Normal
