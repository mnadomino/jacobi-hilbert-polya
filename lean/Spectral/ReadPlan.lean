import Spectral.BandQueries
import Spectral.Retained
import Spectral.TentCost

/-! First measurements. The general input below does not require a long
exceptional set. Only the construction from the selected pieces does. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real Pressure
open scoped Topology

structure ReadPlan where
  ι : Type
  [finite : Fintype ι]
  z : ι → ℝ
  rad : ι → ℝ
  size : ∀ i, 0 < rad i ∧ rad i ≤ 1/4
  I : Set ℝ
  cover : ∀ v ∈ I, ∃ i, |v - z i| ≤ rad i / 512

attribute [instance] ReadPlan.finite

variable {q J l : ℕ} {H : ℝ} {s : Selection q J}

def ReadPlan.cost (r : ReadPlan) (q J l : ℕ) (H : ℝ) :=
  ∑ i, charge (bandM q J l) H ((q : ℝ)^l) (bandX q J l) (r.z i)

def ReadPlan.valid (r : ReadPlan) (s : Selection q J) (l : ℕ) (H : ℝ) : Prop :=
  (∀ i, ∀ v ∈ Icc (r.z i - r.rad i) (r.z i + r.rad i),
    v ∈ bandDomain q J l ∧ bandM q J l * log q + 6 * log (bandM q J l) ≤
      bandM q J l * logMass (log '' innerBand s l) 0 (exp v / bandX q J l)) ∧
  (∀ i, let a := exp (-gap (bandM q J l) H ((q : ℝ)^l) (r.z i))
        a + exp (-(2*a)) < 1)

def ReadPlan.high (r : ReadPlan) (s : Selection q J) (l : ℕ) (H x : ℝ) :=
  bandM q J l * log q + H + 1/10 <
    bandM q J l * logMass (log '' innerBand s l) 0 x + logMass r.I (bandTime q J l) x

theorem ReadPlan.exp_bounds {r : ReadPlan} (hr : r.valid s l H) (hq : q.Prime) (i : r.ι) :
    exp (r.z i) ∈ Icc ((q : ℝ)^l)⁻¹ ((q : ℝ)^l) :=
  band_exp hq (hr.1 i _ (show r.z i ∈ _ from
    ⟨sub_le_self _ (r.size i).1.le, le_add_of_nonneg_right (r.size i).1.le⟩)).1

theorem ReadPlan.cost_nonneg (r : ReadPlan) (hq : q.Prime) (J l : ℕ) (H : ℝ) :
    0 ≤ r.cost q J l H := by
  have hx := bandX_pos (J := J) (l := l) hq
  exact Finset.sum_nonneg fun _ _ => by unfold charge; positivity

variable {p : Pieces (exceptional s l)} (r : Retained p H)

def Retained.plan : ReadPlan where
  ι := ↥(p.left.sigma r.net)
  z i := i.val.2
  rad i := r.rad i.val.1
  size i := ⟨r.rad_pos _ (Finset.mem_sigma.mp i.property).1,
    r.rad_le _ (Finset.mem_sigma.mp i.property).1⟩
  I := r.band
  cover v hv := by
    obtain ⟨x,hx,_,z,hz,h⟩ := r.band_cover v hv
    exact ⟨⟨⟨x,z⟩,Finset.mem_sigma.mpr ⟨hx,hz⟩⟩,h⟩

theorem Retained.count :
    (Fintype.card r.plan.ι : ℝ) ≤ (retainedR H : ℝ) * p.left.card := by
  change (Fintype.card ↥(p.left.sigma r.net) : ℝ) ≤ _
  rw [Fintype.card_coe, Finset.card_sigma]
  have h : ∑ i ∈ p.left, (r.net i).card ≤ retainedR H * p.left.card := by
    simpa [mul_comm] using (Finset.sum_le_sum (s := p.left) (fun i hi => r.card i hi))
  exact_mod_cast h

theorem Retained.valid (hq : q.Prime) (hl : 0 < l) (hH : 0 ≤ H)
    (hlarge : H + 2 ≤ log (bandM q J l)) : r.plan.valid s l H := by
  have win (i : r.plan.ι) :
      Icc (r.plan.z i - r.plan.rad i) (r.plan.z i + r.plan.rad i) ⊆ exceptional s l := by
    change ↥(p.left.sigma r.net) at i
    obtain ⟨hx,hz⟩ := Finset.mem_sigma.mp i.property
    exact (r.window _ hx _ hz).trans (p.inside _ hx)
  constructor
  · exact fun i v hv => ⟨(win i hv).1,first_surplus s hq hl (win i hv)⟩
  · intro i
    apply first_budget (exp_pos _)
    have hp := hq.pos
    have hs : speed ((q : ℝ)^l) (r.plan.z i) ≤ 1 := (div_le_one (by positivity)).mpr
      (band_exp hq (win i (show r.plan.z i ∈ _ from ⟨sub_le_self _ (r.plan.size i).1.le,
        le_add_of_nonneg_right (r.plan.size i).1.le⟩)).1).2
    rw [exp_neg, ← one_div, one_div_lt_one_div (by positivity) (by norm_num)]
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    unfold gap
    linarith

theorem Retained.high (fixed : FixedBands) (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l)
    (hm : 16 ≤ bandM q J l) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), r.plan.high s l H x :=
  second_surplus s fixed hq hJ hl hm r.length (fixed _ _ _ _)

#check Retained.valid
#check Retained.high
#print axioms ReadPlan.exp_bounds
#print axioms ReadPlan.cost_nonneg
#print axioms Retained.count
#print axioms Retained.valid
#print axioms Retained.high
end HilbertPolya.Spectral.PrimeBands
