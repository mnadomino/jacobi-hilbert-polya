import Spectral.OperatorPoisson
import Spectral.OperatorEdge
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Translation
open OperatorEdge Real

theorem endpoint_decay {a c B : ℝ} (ha : 0 < a) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧
      B * exp (Real.pi/2*t) * exp (-(a * exp (Real.pi/2*t))) <
        c * exp (-(Real.pi/2)*t) := by
  let t := (6*B / (c*a^3)) / (Real.pi/2)
  have hp : 0 < Real.pi / 2 := by positivity
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨t,ht,?_⟩
  let Z := exp (Real.pi/2*t)
  have hz : 0 < Z := Real.exp_pos _
  have hlt : 6*B < Z*(c*a^3) := by
    apply (div_lt_iff₀ (by positivity : 0 < c*a^3)).mp
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    rw [show Real.pi/2*t = 6*B/(c*a^3) by unfold t; field_simp]
    linarith
  have h3 := Real.pow_div_factorial_le_exp (a*Z) (show 0 ≤ a*Z by positivity) 3
  norm_num [Nat.factorial] at h3
  rw [neg_mul,Real.exp_neg,Real.exp_neg]
  change B*Z*(exp (a*Z))⁻¹ < c*Z⁻¹
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_lt_div_iff₀ (Real.exp_pos _) hz]
  linarith only [mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hz),
    mul_le_mul_of_nonneg_left h3 hc.le]

theorem jets_of_approach (approach : ∀ η : ℂ, η = 1 ∨ η = -1 →
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∃ x : ℝ, |x| = t ∧
      d * Real.exp (Real.pi / 2 * t) ≤ poissonKernel 0 (stripB (edgePoint x)) η ∧
      1 / Real.sqrt (1 - ‖stripB (edgePoint x)‖^2) ≤ C * Real.exp (Real.pi / 2 * t)) :
    ∀ g : X, g ∈ I Theta.K ↔ ∀ z ∈ Arithmetic.XiZeros, ∀ j < Arithmetic.XiOrder z,
      iteratedDeriv j (fourier g) z = 0 := by
  by_contra bad
  obtain ⟨η,M,hη,hM,hup⟩ := Radial.endpoint_obstruction bad
  obtain ⟨d,C,hd,hC,happ⟩ := approach η hη
  obtain ⟨c,hc,hlo⟩ := edge_lower
  obtain ⟨t,ht,small⟩ := endpoint_decay (mul_pos hM hd) hc
    (mul_nonneg (norm_nonneg Theta.K) hC.le)
  obtain ⟨x,hx,hpo,hpre⟩ := happ t ht
  have low := hlo x
  rw [hx] at low
  have hi := hup _ (norm_stripB_lt_one _ (edgePoint_mem x))
  apply small.not_ge
  refine (low.trans hi).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
  · simpa only [← mul_div_assoc,mul_one,mul_assoc] using
      mul_le_mul_of_nonneg_left hpre (norm_nonneg Theta.K)
  · rw [mul_assoc M d]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hpo hM.le))

#check endpoint_decay
#print axioms endpoint_decay
#check jets_of_approach
#print axioms jets_of_approach

end HilbertPolya.Spectral.Translation
