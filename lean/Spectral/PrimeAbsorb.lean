import Spectral.PrimeSmall

/-! Summed inequality and absorption of the lower-order terms above a fixed threshold. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset Filter

def charge (K : ℕ) := 1400 + 7 * (376 + 2 * Real.log K)

theorem average_majorant {K : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    K * ((Real.log x)^2 * |ratio x|) ≤ (∑ k ∈ Ioc 0 K, mean x k) +
      K * (charge K * (1 + Real.log x)) := by
  have hs : (∑ _k ∈ Ioc 0 K, (Real.log x)^2 * |ratio x|) ≤
      ∑ k ∈ Ioc 0 K, (mean x k + charge K * (1 + Real.log x)) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have ht := Real.log_le_log (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr hu)
    refine (shifted_majorant hx hl).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_right (by unfold charge; linarith)
      (by linarith [Real.log_nonneg hx])
  simpa only [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] using hs

theorem absorb (a Y C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ,
      (Real.log x)^2 * v ≤ a * ((Real.log x)^2 + 2*Real.log x + 188) +
        5*Y*(2*Real.log x + 188) + C * (1+Real.log x) → v ≤ a + d := by
  let P := 2*a + 10*Y + C
  let Q := 188*a + 940*Y + C
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((P + |Q|)/d))]
    with x h1 h2
  intro v h
  have hp : 0 < Real.log x := by linarith
  have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h2) hp.le
  have hq : Q ≤ |Q| * Real.log x :=
    (le_abs_self Q).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  apply (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp
  unfold P Q at ht
  unfold Q at hq
  linarith

#check average_majorant
#check absorb
#print axioms average_majorant
#print axioms absorb
end HilbertPolya.Spectral.PrimeBands.Dilation
