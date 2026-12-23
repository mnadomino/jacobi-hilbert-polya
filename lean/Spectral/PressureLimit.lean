import Spectral.PressureStep

/-! A deterministic finite proof of S (4) from the local comparison. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

namespace Pressure

variable {gain : ℕ → ℝ} {D C ε : ℝ}

theorem Bend.limit (b : Bend gain D C ε) (he : 0 < ε) (hd : 0 < D) (hc : 0 ≤ C) :
    ∀ᶠ t : ℕ in atTop, gain t ≤ D*C + 3*ε := by
  obtain ⟨A,ha,hk,hl⟩ := b.barrier he
  obtain ⟨a,hpos,step⟩ := b.step
  have ht : Tendsto (fun n : ℕ => D / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => D * (D/(n : ℝ)) * (1 + A*b.variance)) atTop (nhds 0) := by
    simpa using (ht.const_mul D).mul_const (1 + A*b.variance)
  obtain ⟨n,hn,hna,hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((ht.eventually (gt_mem_nhds hpos)).and (ht'.eventually (gt_mem_nhds he)))).exists
  let α := D / (n : ℝ)
  have hα : 0 < α := by unfold α; positivity
  have hD : (n : ℝ) * α = D := mul_div_cancel₀ _ (by positivity)
  have hη : 0 < α^2 := by positivity
  have hi := b.backward he hc ha hk hl hα hη
    (fun r hr x hx => step α ⟨hα,hna⟩ r hr x hx _ hη) n 0 le_rfl (by rwa [zero_add]) 0
  filter_upwards [hi] with t ht
  apply (b.start t).trans
  apply ht.trans
  rw [norm_zero]
  have hh : D * α * (1 + A*b.variance) < ε := hsmall
  calc
    _ = 2*ε + ((n : ℝ)*α)*C + ((n : ℝ)*α)*α*(1 + A*b.variance) := by ring
    _ ≤ _ := by rw [hD]; linarith

/-- At fixed arithmetic data the straight costs and time are independent of
the bend tolerance. All other data, including directions, can change. -/
structure Comparison (gain : ℕ → ℝ) (budget : ℝ) where
  D : ℝ
  C : ℝ
  time : 0 < D
  cost : 0 ≤ C
  paid : D*C ≤ budget
  bends : ∀ ε : ℝ, 0 < ε → Nonempty (Bend gain D C ε)

theorem Comparison.upper {budget : ℝ} (c : Comparison gain budget) (e : ℝ) (he : 0 < e) :
    ∀ᶠ t in atTop, gain t ≤ budget + e := by
  obtain ⟨b⟩ := c.bends (e/3) (by positivity)
  filter_upwards [b.limit (by positivity) c.time c.cost] with t ht
  linarith [c.paid]

/-- The same intermediate value must occur in both comparisons.
All pressures are per lane. The lower estimate need only recur cofinally. -/
theorem two_lists {u v g err : ℝ} {old middle last : ℕ → ℝ}
    (first : Comparison (fun t => middle t - old t) u)
    (second : Comparison (fun t => last t - middle t) v)
    (decoder : ∀ e : ℝ, 0 < e → ∃ᶠ t in atTop, g ≤ last t - old t + err + e) :
    g ≤ u + v + err := by
  by_contra! h
  let e := (g - (u + v + err))/4
  have he : 0 < e := by unfold e; linarith
  obtain ⟨t,ht,h₁,h₂⟩ := ((decoder e he).and_eventually
    ((first.upper e he).and (second.upper e he))).exists
  dsimp only [e] at ht h₁ h₂
  linarith

#check two_lists
#print axioms Bend.limit
#print axioms Comparison.upper
#print axioms two_lists
end Pressure
end HilbertPolya.Spectral.PrimeBands
