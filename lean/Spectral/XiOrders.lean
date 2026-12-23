import Spectral.XiFunction

/-! Distinct complex parameters and their analytic orders in paper/introduction.tex.
Horizontal truncation is finite given the strip bound of paper/quotient.tex.
Local finiteness and both order symmetries are unconditional. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic
open Complex Filter Topology
open scoped ComplexConjugate

def XiZeros : Set ℂ := {z | Xi z = 0}

def XiOrder (z : ℂ) : ℕ := analyticOrderNatAt Xi z

/-- The change of variable used in the vertical integral of paper/trace.tex
preserves analytic orders, including at a repeated zero. -/
theorem Xi_order_eq_xi (z : ℂ) :
    analyticOrderAt Xi z = analyticOrderAt xi (1 / 2 + I * z) := by
  let g : ℂ → ℂ := fun w ↦ 1 / 2 + I * w
  have ha : AnalyticAt ℂ g z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hd : HasDerivAt g (I * 1) z := ((hasDerivAt_id' z).const_mul I).const_add _
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := xi) ha (by rw [hd.deriv, mul_one]; exact I_ne_zero)

/-- The extra factors in the completion preserve orders on the positive
half-plane away from the pole. Use the entire reciprocal gamma factor. -/
theorem xi_order_eq_zeta {s : ℂ} (hs : 0 < s.re) (h₁ : s ≠ 1) :
    analyticOrderAt xi s = analyticOrderAt riemannZeta s := by
  have h₀ : s ≠ 0 := ne_of_apply_ne re (by simpa using hs.ne')
  let p : ℂ → ℂ := fun w ↦ 1 / 2 * w * (w - 1)
  let q : ℂ → ℂ := fun w ↦ (Gammaℝ w)⁻¹
  have hp : AnalyticAt ℂ p s :=
    (analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)
  have hq : AnalyticAt ℂ q s := differentiable_Gammaℝ_inv.analyticAt _
  have hp₀ : p s ≠ 0 := by simp [p, h₀, sub_ne_zero.mpr h₁]
  have hq₀ : q s ≠ 0 := inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
  have he : xi * q =ᶠ[𝓝 s] p * riemannZeta := by
    filter_upwards [eventually_ne_nhds h₀, eventually_ne_nhds h₁] with w hw hw'
    simp only [Pi.mul_apply, xi_eq_completed hw hw', riemannZeta_def_of_ne_zero hw,
      div_eq_mul_inv, mul_assoc, p, q]
  have e := analyticOrderAt_congr he
  rwa [analyticOrderAt_mul (differentiable_xi.analyticAt s) hq,
    analyticOrderAt_mul hp (analyticOn_riemannZeta s h₁),
    hp.analyticOrderAt_eq_zero.mpr hp₀, hq.analyticOrderAt_eq_zero.mpr hq₀,
    add_zero, zero_add] at e

theorem XiOrder_eq_zeta {z : ℂ} (hs : 0 < (1 / 2 + I * z).re) (h₁ : 1 / 2 + I * z ≠ 1) :
    XiOrder z = analyticOrderNatAt riemannZeta (1 / 2 + I * z) :=
  congrArg ENat.toNat ((Xi_order_eq_xi z).trans (xi_order_eq_zeta hs h₁))

theorem Xi_order_finite (z : ℂ) : analyticOrderAt Xi z ≠ ⊤ := by
  intro h
  have ha : AnalyticOnNhd ℂ Xi Set.univ := fun w _ ↦ analyticAt_Xi w
  exact Xi_ne_zero (ha.eq_of_eventuallyEq (g := 0) (z₀ := z)
    (fun _ _ ↦ analyticAt_const) (analyticOrderAt_eq_top.mp h))

theorem Xi_isolated (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, Xi w ≠ 0 :=
  (analyticAt_Xi z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h ↦ Xi_order_finite z (analyticOrderAt_eq_top.mpr h))

theorem XiZeros_closed_discrete : IsClosed XiZeros ∧ IsDiscrete XiZeros := by
  rw [isClosed_and_discrete_iff]
  intro z
  rw [disjoint_principal_right]
  exact Xi_isolated z

theorem XiZeros_finite_inter {K : Set ℂ} (hK : IsCompact K) : (K ∩ XiZeros).Finite :=
  (hK.inter_right XiZeros_closed_discrete.1).finite
    (XiZeros_closed_discrete.2.mono Set.inter_subset_right)

theorem XiZeros_bounded (strip : ∀ z ∈ XiZeros, |z.im| ≤ 1 / 2) (R : ℝ) :
    {z ∈ XiZeros | |z.re| ≤ R}.Finite := by
  refine (XiZeros_finite_inter (isCompact_closedBall (0 : ℂ) (R + 1 / 2))).subset ?_
  rintro z ⟨hz, hr⟩
  refine ⟨?_, hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_abs_re_add_abs_im z).trans (add_le_add hr (strip z hz))

theorem XiOrder_pos_iff (z : ℂ) : 0 < XiOrder z ↔ z ∈ XiZeros := by
  rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞), XiOrder,
    Nat.cast_analyticOrderNatAt (Xi_order_finite z), (analyticAt_Xi z).analyticOrderAt_ne_zero]
  rfl

theorem XiOrder_neg (z : ℂ) : XiOrder (-z) = XiOrder z := by
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ -w) z := analyticAt_id.neg
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := Xi) ha (by simp [deriv_neg''])
  rw [show (Xi ∘ fun w ↦ -w) = Xi from funext Xi_neg] at h
  exact congrArg ENat.toNat h.symm

theorem XiOrder_conj (z : ℂ) : XiOrder (conj z) = XiOrder z := by
  obtain ⟨g, ha, hn, he⟩ := (analyticAt_Xi z).analyticOrderAt_ne_top.mp (Xi_order_finite z)
  refine ((analyticAt_Xi (conj z)).analyticOrderNatAt_eq_iff
    (Xi_order_finite (conj z))).mpr ⟨fun w ↦ conj (g (conj w)),
    analyticAt_reflect (by simpa using ha), by simpa using hn, ?_⟩
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
    simpa using continuous_conj.tendsto (conj z)
  filter_upwards [ht.eventually he] with w hw
  simpa only [Xi_conj, conj_conj, smul_eq_mul, map_mul, map_pow, map_sub, XiOrder]
    using congrArg (starRingEnd ℂ) hw

theorem XiZeros_orders : ∀ z ∈ XiZeros, 0 < XiOrder z :=
  fun z ↦ (XiOrder_pos_iff z).mpr

theorem XiZeros_neg : ∀ z ∈ XiZeros, -z ∈ XiZeros ∧ XiOrder (-z) = XiOrder z := by
  intro z hz
  exact ⟨(Xi_neg z).trans hz, XiOrder_neg z⟩

theorem XiZeros_conjugate :
    ∀ z ∈ XiZeros, conj z ∈ XiZeros ∧ XiOrder (conj z) = XiOrder z := by
  intro z hz
  refine ⟨?_, XiOrder_conj z⟩
  change Xi z = 0 at hz
  change Xi (conj z) = 0
  rw [Xi_conj, hz, map_zero]

#check Xi_order_eq_xi
#check xi_order_eq_zeta
#check XiOrder_eq_zeta
#check Xi_order_finite
#check Xi_isolated
#check XiZeros_closed_discrete
#check XiZeros_finite_inter
#check XiZeros_bounded
#check XiOrder_pos_iff
#check XiZeros_orders
#check XiZeros_neg
#check XiZeros_conjugate
#print axioms Xi_order_eq_xi
#print axioms xi_order_eq_zeta
#print axioms XiOrder_eq_zeta
#print axioms Xi_order_finite
#print axioms Xi_isolated
#print axioms XiZeros_closed_discrete
#print axioms XiZeros_finite_inter
#print axioms XiZeros_bounded
#print axioms XiOrder_pos_iff
#print axioms XiZeros_orders
#print axioms XiZeros_neg
#print axioms XiZeros_conjugate

end HilbertPolya.Spectral.Arithmetic
