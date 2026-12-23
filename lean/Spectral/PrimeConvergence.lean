import Spectral.PrimeAbsorb
import Spectral.PrimeTail
import Spectral.PrimeImprove
import Spectral.PrimeIterate

/-! Elementary convergence via a fixed decrement for each tolerance. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation
open Finset Filter

theorem decrement {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 2*r ≤ b →
      (∀ᶠ x : ℝ in atTop, |ratio x| ≤ b) → (∀ᶠ x : ℝ in atTop, |ratio x| ≤ b-c) := by
  obtain ⟨K,hK,hs⟩ := small_value hr
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (0 : ℝ) < K := by linarith
  have hc : 0 < r / K / 2 := by positivity
  refine ⟨r/K/2, hc, ?_⟩
  intro b hb hold
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hold.and (eventually_ge_atTop 1))
  have hy := (hY Y le_rfl).2
  have hg := improve hr hb hy hK (fun x hx => (hY x hx).1) hs
  have ha : 0 ≤ b - r/K := by linarith [div_le_self hr.le hk]
  have hu : 1 ≤ (K : ℝ)*Y := one_le_mul_of_one_le_of_one_le hk hy
  filter_upwards [eventually_ge_atTop (1 : ℝ), absorb (b-r/K) (K*Y) (charge K) hc] with x hx hl
  have ht := (average_majorant (K := K) hx).trans
    (add_le_add (mean_bound hx hu ha hK hg) le_rfl)
  rw [← mul_add] at ht
  have h := hl _ ((mul_le_mul_iff_right₀ hp).mp ht)
  linarith

theorem ratio_limit : Tendsto ratio atTop (nhds 0) :=
  iterate_bound ratio ratio_bound fun _ hr => decrement hr

theorem psi_limit : Tendsto (fun x : ℝ => psi x / x) atTop (nhds 1) := by
  have h := ratio_limit.add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hp : 0 < x := by linarith
  simp only [ratio, ite_eq_left hx, error, sub_div, div_self hp.ne', sub_add_cancel]

#check decrement
#check ratio_limit
#check psi_limit
#print axioms decrement
#print axioms ratio_limit
#print axioms psi_limit
end HilbertPolya.Spectral.PrimeBands.Dilation
