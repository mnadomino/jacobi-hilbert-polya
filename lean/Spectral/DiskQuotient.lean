import Spectral.DiskData

/-! Finite factor removal for the vertical rectangle, including repeated zeros. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology
open scoped Classical

/-- Extend the quotient at the center by the value of its local analytic factor. -/
private theorem remove_order {f : ℂ → ℂ} {u : ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (ho : analyticOrderAt f u = n) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, f w = (w - u)^n * g w) ∧ g u ≠ 0 := by
  obtain ⟨h, ha, hn, he⟩ := (hf.analyticAt u).analyticOrderAt_eq_natCast.mp ho
  simp only [smul_eq_mul] at he
  let g := fun w : ℂ ↦ if w = u then h u else f w / (w - u)^n
  have hoff (w : ℂ) (hw : w ≠ u) : (w - u)^n ≠ 0 :=
    pow_ne_zero n (sub_ne_zero.mpr hw)
  refine ⟨g, ?_, ?_, by simpa [g] using hn⟩
  · intro w
    by_cases hw : w = u
    · subst w
      apply (ha.congr (g := g) ?_).differentiableAt
      filter_upwards [he] with x hx
      by_cases hxu : x = u
      · simp [g, hxu]
      · simp only [g, ite_eq_right hxu, hx, mul_div_cancel_left₀ _ (hoff x hxu)]
    · have hd : DifferentiableAt ℂ (fun x ↦ f x / (x - u)^n) w :=
        (hf w).div ((differentiableAt_id.sub_const u).pow n) (hoff w hw)
      apply hd.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hw] with x hx
      simp [g, hx]
  · intro w
    by_cases hw : w = u
    · subst w
      simpa [g] using he.self_of_nhds
    · simp only [g, ite_eq_right hw, mul_div_cancel₀ _ (hoff w hw)]

/-- At each new point the previous factors are units, so the order to remove
is still exactly the order of Xi in the parameter coordinate. -/
private theorem finite_quotient (S : Finset XiZeros) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ w, xi w = (∏ z ∈ S, (w - coord z)^XiOrder z) * g w) ∧
      ∀ z ∈ S, g (coord z) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨xi, differentiable_xi, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨f, hf, he, hn⟩ := ih
    let P := fun w : ℂ ↦ ∏ z ∈ S, (w - coord z)^XiOrder z
    have hp : Differentiable ℂ P := by
      apply Differentiable.fun_finsetProd
      intro z _
      exact (differentiable_id.sub_const (coord z)).pow _
    have hne : P (coord a) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro z hz
      apply pow_ne_zero
      apply sub_ne_zero.mpr
      intro e
      have haz : a = z := Subtype.ext (by simpa using congrArg parameter e)
      exact ha (haz.symm ▸ hz)
    have ho : analyticOrderAt f (coord a) = (XiOrder a : ℕ∞) := by
      have h := analyticOrderAt_mul (hp.analyticAt (coord a)) (hf.analyticAt (coord a))
      rw [← show xi = P * f from funext he,
        (hp.analyticAt _).analyticOrderAt_eq_zero.mpr hne, zero_add] at h
      rw [← h, XiOrder, Nat.cast_analyticOrderNatAt (Xi_order_finite a)]
      exact (Xi_order_eq_xi a).symm
    obtain ⟨g, hg, eg, ng⟩ := remove_order hf ho
    refine ⟨g, hg, ?_, ?_⟩
    · intro w
      rw [he w, eg w, Finset.prod_insert ha, ← mul_assoc, mul_comm _ ((w - coord a)^XiOrder a)]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ng
      · intro h
        exact hn z hz (by rw [eg, h, mul_zero])

/-- Removing parameters through radius 4R leaves an entire quotient with no
zeros on the closed disk of radius 3R in the completion coordinate. -/
theorem disk_quotient (R : ℝ) (hr : 4 ≤ R) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ w, xi w = removed R w * g w) ∧
      ∀ w : ℂ, ‖w‖ ≤ 3*R → g w ≠ 0 := by
  obtain ⟨g, hg, he, hn⟩ := finite_quotient (roots R)
  refine ⟨g, hg, he, ?_⟩
  intro w hw h
  have hz : parameter w ∈ XiZeros := by
    change xi (coord (parameter w)) = 0
    rw [coord_parameter, he, h, mul_zero]
  have hm : (⟨parameter w, hz⟩ : XiZeros) ∈ roots R := by
    rw [mem_roots]
    exact (param_norm w).trans (by linarith)
  exact hn _ hm (by simpa only [coord_parameter] using h)

#check disk_quotient
#print axioms disk_quotient
end HilbertPolya.Spectral.PrimeBands
