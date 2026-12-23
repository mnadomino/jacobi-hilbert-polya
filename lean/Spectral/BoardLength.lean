import Spectral.CommonBoard
import Spectral.ScaleCost
import Spectral.PrescribedDetection

/-! S §4 to (6.1). The exceptional set is formed only after the choice
of the arithmetic data at that scale. No analytic zero data enter here. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real Pressure Refinement

variable {q J l : ℕ} {H C : ℝ} {s : Selection q J}

theorem Board.short (a : Board s l H C) (fixed : FixedBands) (hq : q.Prime)
    (hJ : 2 ≤ J) (hl : 0 < l) (hH : 0 ≤ H) (hc : 0 ≤ C)
    (hm : 16 ≤ bandM q J l) (hlog : H + 2 ≤ log (bandM q J l))
    (tail : ∀ k : ℝ,
      k ≤ 2 * (cellCount q J l : ℝ) * upper q J l + 1 + 4 * l * log q →
      C * log (bandM q J l) / ((q : ℝ)^l)^87 +
        ((retainedR H : ℝ) * exp (1+H)) * k * ((q : ℝ)^l)^2 / bandM q J l ^ 6 ≤ 1/2) :
    volume.real (exceptional s l) < H + 1/8 := by
  by_contra! h
  obtain ⟨p,hk⟩ := exceptional_cover s hq l
  let r := p.retain_of_le hH h
  have hv := r.valid hq hl hH hlog
  obtain ⟨b⟩ := a.install r.plan hv
  have hg := b.bound hq a.nonneg (r.high fixed hq hJ hl hm)
  have hb := one_le_pow₀ (show 1 ≤ (q : ℝ) by exact_mod_cast hq.one_lt.le) (n := l)
  have h₁ := first_cost (H := H) (U := a.U) r.plan.z (zero_lt_one.trans_le hb)
    (show 0 < bandM q J l by linarith) (bandX_pos (J := J) (l := l) hq) (ReadPlan.exp_bounds hv hq) r.count
  have h₂ := restore_cost hb (show 1 ≤ bandM q J l by linarith)
    (by linarith) hc a.restoration
  unfold ReadPlan.cost at hg
  unfold bandX at h₁ hg
  linarith only [hg,h₁,h₂,tail _ hk,a.small,a.lower]

/-- The finite example and pointwise local estimates need only be
constructed at arbitrarily large scales of the prescribed selection. -/
def LocalInputs (J : ℕ) (hq : q.Prime) (large : 1000000 < q) : Prop :=
  ∃ H C : ℝ, 0 ≤ H ∧ 0 ≤ C ∧ ∃ᶠ l : ℕ in atTop,
    Regular (prescribed J hq large) l → Nonempty (Board (prescribed J hq large) l H C)

theorem length_of_local (fixed : FixedBands) (hq : q.Prime) (large : 1000000 < q)
    (hJ : 100000 ≤ J) (source : LocalInputs J hq large) : LengthBound J hq large := by
  obtain ⟨H,C,hH,hC,supply⟩ := source
  have big : 2 ≤ J := by omega
  have grow := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (q : ℝ) by exact_mod_cast hq.one_lt)
  have tail := scale_cost hq hJ
    (show 0 ≤ (retainedR H : ℝ) * exp (1+H) by positivity) hC
  refine ⟨H,hH,?_⟩
  apply (supply.and_eventually ((eventually_gt_atTop 0).and
    ((grow.eventually (eventually_ge_atTop (max 16 (exp (H+2))))).and tail))).mono
  rintro l ⟨hs,hl,hb,ht⟩
  obtain ⟨a⟩ := hs (regular _ hq big hl)
  have hm : max 16 (exp (H+2)) ≤ bandM q J l := hb.trans (outer_scale hq big hl).2
  obtain ⟨hm,hlog⟩ := max_le_iff.mp hm
  exact (a.short fixed hq big hl hH hC hm
    ((Real.le_log_iff_exp_le (by linarith)).mpr hlog) ht).le

#check Board.short
#check length_of_local
#print axioms Board.short
#print axioms length_of_local
end HilbertPolya.Spectral.PrimeBands
