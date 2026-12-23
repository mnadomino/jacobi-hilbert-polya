import Spectral.ReadPlan
import Spectral.PressureLimit

/-! The remaining local arithmetic interface of O, P and S. One old
pressure, one enlarged base, and one final measurement on each lane.
This module proves the contradiction conditional on the local inputs. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Pressure Real
open scoped Topology

variable {q J l : ℕ} {H C : ℝ} {s : Selection q J}

/-- Geometry passed to the integer example, independent of the length test. -/
structure Regular (s : Selection q J) (l : ℕ) : Prop where
  orbit : ∀ x : ℝ, 0 < x → ∃ n : ℤ, x * (q : ℝ)^n ∈ outerBand s l
  location : outerBand s l ⊆ Icc ((q : ℝ)^l)⁻¹ ((q : ℝ)^l)
  count : (cellCount q J l : ℝ) ≤ bandM q J l ^ 100
  apart : ∀ i k, i ≠ k → Disjoint (interior (outerCell s l i)) (interior (outerCell s l k))
  width : volume.real (log '' outerBand s l) = log q
  loss : volume.real ((log '' outerBand s l) \ (log '' innerBand s l)) ≤ (bandM q J l ^ 3)⁻¹
  margin : ∀ x ∈ innerBand s l,
    Metric.closedBall x (bandM q J l ^ 100)⁻¹ ⊆ interior (outerBand s l)

theorem regular (s : Selection q J) (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l) :
    Regular s l :=
  ⟨fun _ hx => outer_orbit s l hq hx,outer_location s hq hl,outer_count hq hJ hl,
    fun _ _ h => outer_disjoint s hq h,outer_length s l hq,
    (outer_trim_loss s hq hJ hl).trans_le (outer_trim_le hq hJ hl),
    fun _ hx => inner_margin s hq hJ hl hx⟩

def LocalSteps (gain : ℕ → ℝ) (D C : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Nonempty (Bend gain D C ε)

/-- The threshold for the last crossing may depend on all earlier data.
Use one common sequence of positive displays tending to infinity for old,
middle and final, for example t + 1. Cofinality of the range alone would
not suffice. Only local one-step inequalities and endpoint controls are requested. -/
structure Installed (s : Selection q J) (l : ℕ) (H U g err : ℝ)
    (old : ℕ → ℝ) (r : ReadPlan) where
  middle : ℕ → ℝ
  first : LocalSteps (fun t => middle t - old t)
    ((q : ℝ)^l / (2*bandX q J l)) (U + r.cost q J l H)
  aux : ℕ
  prime : aux.Prime
  fallback : ℝ
  nonneg : 0 ≤ fallback
  τ : ℝ
  pos : 0 < τ
  last : ∀ T ∈ Ioo (0 : ℝ) τ, (∀ x ∈ Ioc (0 : ℝ) (2*T), r.high s l H x) →
    ∃ final : ℕ → ℝ,
      LocalSteps (fun t => final t - middle t) (lastTime T aux) (fallback + log 65 / T) ∧
      ∀ e : ℝ, 0 < e → ∃ᶠ t in atTop, g ≤ final t - old t + err + e

/-- All quantities are per lane. The integer excess, restoration allowance
and low list are fixed before the first requests. -/
structure Board (s : Selection q J) (l : ℕ) (H C : ℝ) where
  old : ℕ → ℝ
  g : ℝ
  lower : 3 < g
  err : ℝ
  small : err ≤ 1
  U : ℝ
  nonneg : 0 ≤ U
  restoration : U ≤ C * (bandM q J l ^ 2 * ((q : ℝ)^l)^12 * log (bandM q J l) +
    (bandM q J l ^ 6)⁻¹)
  install : ∀ r : ReadPlan, r.valid s l H → Nonempty (Installed s l H U g err old r)

theorem restore_cost {b m U : ℝ} (hb : 1 ≤ b) (hm : 1 ≤ m) (hm' : 1 ≤ log m)
    (hc : 0 ≤ C) (hu : U ≤ C * (m^2 * b^12 * log m + (m^6)⁻¹)) :
    b/(2*(m^2*b^100))*U ≤ C*log m/b^87 := by
  have h : (m^6)⁻¹ ≤ m^2*b^12*log m :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ hm)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hm) (one_le_pow₀ hb)) hm')
  have hb' : 0 < b := by linarith
  have hm'' : 0 < m := by linarith
  calc
    _ ≤ b/(2*(m^2*b^100))*(C * (m^2*b^12*log m + m^2*b^12*log m)) :=
      mul_le_mul_of_nonneg_left (hu.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hc)) (by positivity)
    _ = _ := by field_simp; ring

theorem Installed.bound {r : ReadPlan} {U g err : ℝ} {old : ℕ → ℝ}
    (a : Installed s l H U g err old r) (hq : q.Prime) (hu : 0 ≤ U)
    (high : ∀ᶠ x in 𝓝[>] (0 : ℝ), r.high s l H x) :
    g ≤ (q : ℝ)^l / (2*bandX q J l) * (U + r.cost q J l H) + 85/108 + err := by
  obtain ⟨d,hd,hall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp high
  change 0 < d at hd
  let T := min (min (d/2) (a.τ/2)) (1/(20*(a.fallback+1)))
  have hf := a.nonneg
  have hτ := a.pos
  have ht : 0 < T := by unfold T; positivity
  have hT : T ≤ d/2 := (min_le_left ..).trans (min_le_left ..)
  have htτ : T < a.τ :=
    ((min_le_left ..).trans (min_le_right ..)).trans_lt (by linarith)
  have hs : T * a.fallback ≤ 1/20 := by
    have h := (le_div_iff₀ (show 0 < 20*(a.fallback+1) by positivity)).mp
      (show T ≤ 1/(20*(a.fallback+1)) from min_le_right ..)
    linarith
  obtain ⟨final,second,decode⟩ := a.last T ⟨ht,htτ⟩
    (fun _ hx => hall ⟨hx.1,hx.2.trans (by linarith)⟩)
  obtain ⟨h₁,h₂,h₃⟩ := last_cost ht
    (show 1 ≤ (a.aux : ℝ) by exact_mod_cast a.prime.one_lt.le) hf hs
  have hp := hq.pos
  have hx := bandX_pos (J := J) (l := l) hq
  apply two_lists (old := old) (middle := a.middle) (last := final) _ _ decode
  · exact ⟨_,_,by positivity,add_nonneg hu (r.cost_nonneg hq J l H),le_rfl,a.first⟩
  · exact ⟨_,_,h₁,h₂,h₃.le,second⟩

#check Board
#check Installed.bound
#print axioms regular
#print axioms restore_cost
#print axioms Installed.bound
end HilbertPolya.Spectral.PrimeBands
