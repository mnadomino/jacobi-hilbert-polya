import Spectral.CommonBoard
import Spectral.StraightReads

/-! A single retained plan and one final crossing suffice. The evaluator
is a parameter. Its realization by arithmetic prices and actual placements
is a separate obligation. Identical profiles retain their multiplicities. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real Pressure
open scoped Topology

/-- The arguments of pay are the observations added to the fixed old
list, followed by the common positive display. Prices here are total. -/
structure LaneCosts where
  n : ℕ
  lanes : 0 < n
  pay : Multiset (Fin n × (ℝ → ℝ)) → ℕ → ℝ

namespace LaneCosts
variable (d : LaneCosts)

def atDisplay (W : Multiset (Fin d.n × (ℝ → ℝ))) (t : ℕ) := d.pay W (t+1) / d.n
def firstList (r : ReadPlan) (X : ℝ) :=
  (Finset.univ : Finset (Fin d.n × r.ι)).val.map
    fun j => (j.1, firstTent (r.rad j.2) (exp (r.z j.2)/X))
def lastList (T p : ℝ) :=
  (Finset.univ : Finset (Fin d.n)).val.map fun j => (j, lastTent T p)

theorem sizes (r : ReadPlan) (X T p : ℝ) :
    (d.firstList r X).card = d.n * Fintype.card r.ι ∧
    (d.lastList T p).card = d.n := by simp [firstList,lastList]

end LaneCosts

variable {q J l : ℕ} {H C : ℝ} {s : Selection q J}

/-- No simultaneous construction for arbitrary valid plans is needed.
The last list is requested once below a cutoff allowed by both weights. -/
structure OnePlan (s : Selection q J) (l : ℕ) (H U g err : ℝ) (d : LaneCosts)
    (r : ReadPlan) where
  first : LocalSteps (fun t => d.atDisplay (d.firstList r (bandX q J l)) t - d.atDisplay 0 t)
    ((q : ℝ)^l / (2*bandX q J l)) (U + r.cost q J l H)
  aux : ℕ
  prime : aux.Prime
  large : 2 * ⌊exp (bandM q J l ^ 2 / 2)⌋₊ < aux
  fallback : ℝ
  nonneg : 0 ≤ fallback
  choose : ∀ δ : ℝ, 0 < δ → (∀ x ∈ Ioc (0 : ℝ) δ, r.high s l H x) →
    ∃ T : ℝ, 0 < T ∧ 2*T ≤ δ ∧ T*fallback ≤ 1/20 ∧
      let A := d.firstList r (bandX q J l)
      let B := d.lastList T aux
      LocalSteps (fun t => d.atDisplay (A+B) t - d.atDisplay A t)
        (lastTime T aux) (fallback + log 65 / T) ∧
      ∀ e : ℝ, 0 < e → ∃ᶠ t in atTop, g ≤ d.atDisplay (A+B) t - d.atDisplay 0 t + err + e

theorem OnePlan.bound {r : ReadPlan} {U g err : ℝ} {d : LaneCosts}
    (a : OnePlan s l H U g err d r) (hq : q.Prime) (hu : 0 ≤ U)
    (high : ∀ᶠ x in 𝓝[>] (0 : ℝ), r.high s l H x) :
    g ≤ (q : ℝ)^l / (2*bandX q J l) * (U + r.cost q J l H) + 85/108 + err := by
  obtain ⟨δ,hδ,hall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp high
  obtain ⟨T,ht,_,hs,h⟩ := a.choose δ hδ (fun _ hx => hall hx)
  obtain ⟨second,decoder⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := last_cost ht
    (show 1 ≤ (a.aux : ℝ) by exact_mod_cast a.prime.one_lt.le) a.nonneg hs
  have hp := hq.pos
  have hx := bandX_pos (J := J) (l := l) hq
  let A := d.firstList r (bandX q J l)
  apply two_lists (old := d.atDisplay 0) (middle := d.atDisplay A)
    (last := d.atDisplay (A + d.lastList T a.aux)) _ _ decoder
  · exact ⟨_,_,by positivity,add_nonneg hu (r.cost_nonneg hq J l H),le_rfl,a.first⟩
  · exact ⟨_,_,h₁,h₂,h₃.le,second⟩

/-- The index set is fixed by the cover theorem, the mesh by the
retention rule. No new choice of the original selection is allowed. -/
def chosenPieces (s : Selection q J) (hq : q.Prime) (l : ℕ) :=
  (exceptional_cover s hq l).choose

structure OneExample (s : Selection q J) (hq : q.Prime) (l : ℕ) (H C : ℝ) where
  costs : LaneCosts
  g : ℝ
  lower : 3 < g
  err : ℝ
  small : err ≤ 1
  U : ℝ
  nonneg : 0 ≤ U
  restoration : U ≤ C * (bandM q J l ^ 2 * ((q : ℝ)^l)^12 * log (bandM q J l) +
    (bandM q J l ^ 6)⁻¹)
  install : ∀ hH : 0 ≤ H, ∀ h : H + 1/8 < volume.real (exceptional s l),
    let r := (chosenPieces s hq l).retain hH h
    r.plan.valid s l H → Nonempty (OnePlan s l H U g err costs r.plan)

#check OnePlan.bound
#print axioms LaneCosts.sizes
#print axioms OnePlan.bound
end HilbertPolya.Spectral.PrimeBands
