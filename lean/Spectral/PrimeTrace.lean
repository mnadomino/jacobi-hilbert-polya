import Spectral.PowerKernel
import Spectral.PowerMass
import Spectral.PowerForward
import Spectral.PowerBackward

/-! Separate the forward primes in the arithmetic side of the Gaussian
test. The remaining terms include all positive and negative lengths. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Powers
open Filter Set

def first (q J : ℕ) (T y : ℝ) (p : ℕ) :=
  if p.Prime then Real.log p / p * kernel q J T (Real.log p - y) else 0

def rest (q J : ℕ) (T y : ℝ) (z : ℕ × ℕ) :=
  if z.1.Prime then forward q J T y z.1 z.2 + backward q J T y z.1 z.2 else 0

def trace (q J : ℕ) (T y : ℝ) :=
  (∑' p, first q J T y p) + ∑' z, rest q J T y z

def cost : ℝ := (16 + ∑' p : ℕ, (1 / (p:ℝ)^2)) * (1 + 2 * (1-ratio)⁻¹)

theorem cost_nonneg : 0 ≤ cost := by
  have h := sub_pos.mpr ratio_lt
  have hs : 0 ≤ ∑' p : ℕ, (1 / (p:ℝ)^2) := tsum_nonneg fun _ => by positivity
  unfold cost
  positivity

variable {q J : ℕ} {T δ : ℝ}

theorem first_diff (q J : ℕ) (T δ : ℝ) (p : ℕ) :
    first q J T (T+δ) p - term q J T (-δ) p =
      if p.Prime then correction q J T (T+δ) p else 0 := by
  unfold first term
  split
  · unfold correction weight
    rw [show Real.log p - T + -δ = Real.log p - (T+δ) by ring]
    simp only [div_eq_mul_inv, inv_pow]
    ring
  · exact sub_self 0

theorem trace_error (hq : q.Prime) (hT : 0 < T) (hb : Bounds q J T (T+δ)) :
    Summable (first q J T (T+δ)) ∧ Summable (rest q J T (T+δ)) ∧
    |trace q J T (T+δ) - smooth q J T (-δ)| ≤
      cost * (1+T)^2 * factor q J T (T+δ) := by
  let C := factor q J T (T+δ)
  have hc : 0 ≤ C := factor_nonneg hq _ _ _
  obtain ⟨hs,hm⟩ := major_sum hT.le
  have he (p : ℕ) : ‖first q J T (T+δ) p - term q J T (-δ) p‖ ≤ C * major T p := by
    rw [Real.norm_eq_abs,first_diff]
    split
    · rename_i hp
      exact correction_le hp hc hb.near hb.far
    · rw [abs_zero]
      exact mul_nonneg hc (major_nonneg _ _)
  have ha := hs.hasSum.mul_left C
  have hd := Summable.of_norm_bounded ha.summable he
  have ht := Normal.summable_term (J := J) hq hT (-δ)
  have hf : Summable (first q J T (T+δ)) :=
    (hd.add ht).congr fun _ => sub_add_cancel _ _
  have hsub := (hf.hasSum.sub ht.hasSum).norm_le_of_bounded ha he
  rw [Real.norm_eq_abs] at hsub
  have hr : ∀ p n, |rest q J T (T+δ) (p,n)| ≤ (2*C) * major T p * ratio^n := by
    intro p n
    simp only [rest]
    split
    · rename_i hp
      refine (abs_add_le _ _).trans ?_
      linarith only [forward_le hp hc hb.near hb.far n, backward_le hp hc hb.back n]
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (major_nonneg _ _)) (pow_nonneg ratio_pos.le _)
  obtain ⟨hr₁,hr₂⟩ := joint_bound hs _ hr
  refine ⟨hf,hr₁,?_⟩
  unfold trace smooth
  rw [add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add hsub hr₂).trans
  have h₀ : 0 ≤ (1-ratio)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ratio_lt.le)
  unfold cost
  change _ ≤ _ * C
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hc
    (show 0 ≤ 1 + 2 * (1-ratio)⁻¹ by positivity))]

theorem uniform_trace (hq : q.Prime) (J : ℕ) (d D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ δ ∈ Icc d D,
      Summable (first q J T (T+δ)) ∧ Summable (rest q J T (T+δ)) ∧
      |trace q J T (T+δ) - smooth q J T (-δ)| ≤
        C * (1+T)^2 * Real.exp ((-1/2 + bandVariance J / 8)*T) := by
  have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.pos)
  have hc := cost_nonneg
  refine ⟨cost * Real.log q * Real.exp (-d/2),by positivity,?_⟩
  filter_upwards [eventual_bounds hq J d D,eventually_gt_atTop 0] with T hb hT
  intro δ hδ
  obtain ⟨h₁,h₂,h₃⟩ := trace_error hq hT (hb.2 δ hδ)
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  unfold factor
  calc
    _ ≤ cost * (1+T)^2 * (Real.log q *
        Real.exp (-d/2 + (-1/2 + bandVariance J/8)*T)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hl
      rw [Real.exp_le_exp]
      linarith [hδ.1]
    _ = _ := by rw [Real.exp_add]; ring

#check uniform_trace
#print axioms first_diff
#print axioms trace_error
#print axioms uniform_trace
end HilbertPolya.Spectral.PrimeBands.Powers
