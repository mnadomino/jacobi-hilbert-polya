import Spectral.OnePlan
import Spectral.BoardDetection

/-! Application at one failing pair. This is a conditional verification
of the comparison. Existence of abstract evaluators alone can encode the
desired bound vacuously and is not a source for the arithmetic theorem. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real Pressure Refinement

variable {q J l : ℕ} {H C : ℝ} {s : Selection q J}

theorem OneExample.length (hq : q.Prime) (a : OneExample s hq l H C)
    (fixed : FixedBands) (hJ : 2 ≤ J) (hl : 0 < l) (hH : 0 ≤ H) (hc : 0 ≤ C)
    (hm : 16 ≤ bandM q J l) (hlog : H + 2 ≤ log (bandM q J l))
    (tail : ∀ k : ℝ,
      k ≤ 2 * (cellCount q J l : ℝ) * upper q J l + 1 + 4 * l * log q →
      C * log (bandM q J l) / ((q : ℝ)^l)^87 +
        ((retainedR H : ℝ) * exp (1+H)) * k * ((q : ℝ)^l)^2 / bandM q J l ^ 6 ≤ 1/2) :
    volume.real (exceptional s l) ≤ H + 1/8 := by
  by_contra! h
  let p := chosenPieces s hq l
  let r := p.retain hH h
  have hv := r.valid hq hl hH hlog
  obtain ⟨b⟩ := a.install hH h hv
  have hg := b.bound hq a.nonneg (r.high fixed hq hJ hl hm)
  have hb := one_le_pow₀ (show 1 ≤ (q : ℝ) by exact_mod_cast hq.one_lt.le) (n := l)
  have h₁ := first_cost (H := H) (U := a.U) r.plan.z (zero_lt_one.trans_le hb)
    (show 0 < bandM q J l by linarith) (bandX_pos (J := J) (l := l) hq)
    (ReadPlan.exp_bounds hv hq) r.count
  have h₂ := restore_cost hb (show 1 ≤ bandM q J l by linarith)
    (by linarith) hc a.restoration
  have h₃ := tail (p.left.card : ℝ) (exceptional_cover s hq l).choose_spec
  change a.g ≤ _ * (a.U + r.plan.cost q J l H) + _ + a.err at hg
  unfold ReadPlan.cost at hg
  unfold bandX at h₁ hg
  linarith only [hg,h₁,h₂,h₃,a.small,a.lower]

theorem one_length (theta : Tendsto (fun u => exp (-u)*thetaLog u) atTop (nhds 1))
    (hq : q.Prime) (large : 1000000 < q) (hJ : 100000 ≤ J)
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (supply : ∃ᶠ l : ℕ in atTop, Regular (prescribed J hq large) l →
      Nonempty (OneExample (prescribed J hq large) hq l H C)) : LengthBound J hq large := by
  have big : 2 ≤ J := by omega
  have fixed := (ThetaWindow.intervals (corrected_theta theta)).unions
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
  exact a.length hq fixed big hl hH hC hm ((Real.le_log_iff_exp_le (by linarith)).mpr hlog) ht

#check one_length
#print axioms OneExample.length
#print axioms one_length
end HilbertPolya.Spectral.PrimeBands
