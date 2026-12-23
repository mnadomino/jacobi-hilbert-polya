import Spectral.FullNormal
import Spectral.CostBoxes
import Spectral.SampleBoxes

/-! Detection §§6.1–6.3. The same explicit rule at every positive scale.
At fixed parameters the normalization is the only denominator whose
interval can contain zero. No analytic data are supplied to the search. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Refinement
open Filter Topology MeasureTheory

def evaluator (q J l : ℕ) : Routine q J l where
  eval i p d j :=
    let z := denominator q J l d
    if 0 < z.lo ∨ z.hi < 0 then some (costBox (sampleBox q J l d) d i p j)
    else none

variable {q J l : ℕ}

theorem log_large (h : 1000000 < q) : 1 ≤ Real.log q := by
  have h₁ : 1 ≤ ((logBox 4 1).lo : ℝ) := by
    norm_num [logBox,logPartial,logT]
  exact (h₁.trans (logBox_valid (n := 4) (by decide) 1).1).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ q by omega)))

theorem valid (hq : q.Prime) (hp : 1 ≤ Real.log q) (hl : 0 < l) :
    Valid (evaluator q J l) := by
  intro i p k j b he
  simp only [evaluator] at he
  split at he
  · rename_i hg
    cases Option.some.inj he
    exact costBox_valid hq (sample_valid hq hp hl hg) i p j
  · contradiction

theorem converges (hq : q.Prime) (hp : 1 ≤ Real.log q) (hl : 0 < l) :
    Converges (evaluator q J l) := by
  intro i p j ε hε
  have ht := costBox_tends (w := sampleBox q J l) hq (sample_tends hq hp hl) i p j
  have h := (ht.2.sub ht.1).eventually (gt_mem_nhds
    (show cost q J l i p j - cost q J l i p j < (ε : ℝ) by rw [sub_self]; exact_mod_cast hε))
  have hd : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hd.eventually h,hd.eventually (guard_eventually (J := J) hq hp hl)]
    with k hw hg
  refine ⟨costBox (sampleBox q J l (2^k)) (2^k) i p j,?_,?_⟩
  · simp only [evaluator,ite_eq_left (Or.inl hg)]
  · exact_mod_cast hw.le

/-- Only the parameters are computational inputs. Order 1 is tried first. -/
def prescribed (J : ℕ) (hq : q.Prime) (h : 1000000 < q) : Selection q J :=
  selection hq.pos (evaluator q J) 1 (fun _ _ hl => converges hq (log_large h) hl)

theorem at_scale (hq : q.Prime) (h : 1000000 < q) (hl : 0 < l) :
    Follows (evaluator q J l) (prescribed J hq h) ∧
    Certified (prescribed J hq h) (Normal.law q J) l :=
  ⟨follows hq.pos (evaluator q J) 1 _ hl hl,
   certified_at hq.pos (evaluator q J) 1 _ hl hl (valid hq (log_large h) hl)⟩

theorem prescribed_small (hq : q.Prime) (h : 1000000 < q) (hJ : 100000 ≤ J) :
    Small q J (fun l u => selected (prescribed J hq h) l u -
      smooth q J (bandTime q J l) u) :=
  Normal.approximation hq hJ ((eventually_gt_atTop 0).mono fun _ hl => (at_scale hq h hl).2)

theorem prescribed_approx (hq : q.Prime) (h : 1000000 < q) (hJ : 100000 ≤ J) :
    ∀ᶠ l : ℕ in atTop,
      IntegrableOn (fun u => |selected (prescribed J hq h) l u - smooth q J (bandTime q J l) u|)
        (bandDomain q J l) ∧
      (∫ u in bandDomain q J l, |selected (prescribed J hq h) l u - smooth q J (bandTime q J l) u|) ≤
        1 / bandM q J l :=
  Normal.approx hq hJ ((eventually_gt_atTop 0).mono fun _ hl => (at_scale hq h hl).2)

#check prescribed
#check at_scale
#check prescribed_small
#print axioms evaluator
#print axioms valid
#print axioms converges
#print axioms prescribed
#print axioms at_scale
#print axioms prescribed_small
#print axioms prescribed_approx
end HilbertPolya.Spectral.PrimeBands.Refinement
