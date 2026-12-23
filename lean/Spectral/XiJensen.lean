import Spectral.XiOrders
import Spectral.GaussianRemainder
import Mathlib.Analysis.Complex.JensenFormula

/-! Jensen's bound for the radial order count used in the Gaussian remainder.
The center is i/2, where the entire completion has known value 1/2. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic
open Complex Metric MeromorphicOn

/-- The divisor records exactly the analytic order, including at repeated zeros. -/
theorem Xi_divisor_apply {K : Set ℂ} {z : ℂ} (hz : z ∈ K) :
    divisor Xi K z = (XiOrder z : ℤ) := by
  have ha : AnalyticOnNhd ℂ Xi K := fun w _ ↦ analyticAt_Xi w
  rw [ha.divisor_apply hz, ← Nat.cast_analyticOrderNatAt (Xi_order_finite z)]
  rfl

/-- Jensen's integer sum counts precisely the distinct parameters in K with their orders. -/
theorem Xi_divisor_sum {K : Set ℂ} (hK : IsCompact K) :
    (∑ᶠ z, divisor Xi K z) =
      ∑ z ∈ (XiZeros_finite_inter hK).toFinset, (XiOrder z : ℤ) := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := (XiZeros_finite_inter hK).toFinset)]
  · exact Finset.sum_congr rfl fun z hz ↦ Xi_divisor_apply
      ((XiZeros_finite_inter hK).mem_toFinset.mp hz).1
  intro z hz
  change divisor Xi K z ≠ 0 at hz
  have h : z ∈ K := by
    by_contra hn
    exact hz (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
  rw [Xi_divisor_apply h, Nat.cast_ne_zero] at hz
  exact (XiZeros_finite_inter hK).mem_toFinset.mpr
    ⟨h, (XiOrder_pos_iff z).mp (Nat.pos_of_ne_zero hz)⟩

private theorem Xi_subsum_le_divisor {K : Set ℂ} (hK : IsCompact K)
    (u : Finset XiZeros) (hu : ∀ s ∈ u, s.val ∈ K) :
    (∑ s ∈ u, (XiOrder s : ℝ)) ≤ ((∑ᶠ z, divisor Xi K z) : ℤ) := by
  classical
  rw [Xi_divisor_sum hK, Int.cast_sum]
  simp only [Int.cast_natCast]
  calc
    _ = ∑ z ∈ u.image Subtype.val, (XiOrder z : ℝ) :=
      (Finset.sum_image (f := fun z ↦ (XiOrder z : ℝ)) Subtype.val_injective.injOn).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
      intro z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact (XiZeros_finite_inter hK).mem_toFinset.mpr ⟨hu s hs, s.property⟩

/-- An upper bound on Xi in the origin-centered disk of radius 5L controls
the radial count with multiplicities. The extra 1 in the numerator absorbs
the contribution of the center in Jensen's inequality. -/
theorem radial_of_growth
    (growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 2 ≤ L → ∀ z : ℂ, ‖z‖ ≤ 5 * L →
      ‖Xi z‖ ≤ Real.exp (C * L * Real.log (2 + L))) :
    RadialOrderBound XiZeros XiOrder := by
  obtain ⟨C, hC, hg⟩ := growth
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C + 1) / Real.log 2, 2, by positivity, ?_⟩
  intro L hL u hu
  have hL₀ : 0 < L := by linarith
  have hr : 0 < 2 * L := by positivity
  have hR : 0 < 4 * L := by positivity
  have hc : ‖I / 2‖ = 1 / 2 := by norm_num [norm_div]
  have hlogL : Real.log 2 ≤ Real.log (2 + L) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hM : 1 ≤ Real.exp (C * L * Real.log (2 + L)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hC hL₀.le) (hlog.le.trans hlogL))
  have hbound : ∀ z ∈ sphere (I / 2) |4 * L|,
      ‖Xi z‖ ≤ Real.exp (C * L * Real.log (2 + L)) := by
    intro z hz
    apply hg L hL z
    have ht := dist_triangle z (I / 2) 0
    rw [dist_zero_right, dist_zero_right, hc, mem_sphere.mp hz, abs_of_pos hR] at ht
    linarith
  have hj := AnalyticOnNhd.sum_divisor_le (c := I / 2) (r := 2 * L) (R := 4 * L)
    (f := Xi) (by rwa [abs_of_pos hr]) (by rw [abs_of_pos hr, abs_of_pos hR]; linarith)
    hM (fun z _ ↦ analyticAt_Xi z) (by rw [Xi_half_I]; norm_num) hbound
  refine le_trans (Xi_subsum_le_divisor (isCompact_closedBall (I / 2) |2 * L|) u ?_)
    (hj.trans ?_)
  · intro s hs
    rw [mem_closedBall, abs_of_pos hr]
    have ht := dist_triangle s.val 0 (I / 2)
    rw [dist_zero_right, dist_zero_left, hc] at ht
    linarith [hu s hs]
  · have hratio : 4 * L / (2 * L) = 2 := (div_eq_iff hr.ne').mpr (by ring)
    have hcenter : ‖Xi (I / 2)‖ = 1 / 2 := by rw [Xi_half_I]; norm_num [norm_div]
    rw [hcenter, hratio, ← inv_eq_one_div, div_inv_eq_mul,
      Real.log_mul (Real.exp_pos _).ne' (by norm_num),
      Real.log_exp, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog.le
    have hcost : Real.log 2 ≤ L * Real.log (2 + L) :=
      hlogL.trans (le_mul_of_one_le_left (hlog.le.trans hlogL) (by linarith))
    linarith

#check Xi_divisor_apply
#check Xi_divisor_sum
#check radial_of_growth
#print axioms Xi_divisor_apply
#print axioms Xi_divisor_sum
#print axioms radial_of_growth

end HilbertPolya.Spectral.Arithmetic
