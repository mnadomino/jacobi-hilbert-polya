import Spectral.Refinement

/-! Rational range operations for the ordered evaluation of costs.
Reciprocals only certify on intervals strictly to one side of zero. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.GreedyCost.Box
open Filter Topology
def Holds (a : Box) (x : ℝ) := (a.lo : ℝ) ≤ x ∧ x ≤ a.hi
def Tends (a : ℕ → Box) (x : ℝ) :=
  Tendsto (fun n => ((a n).lo : ℝ)) atTop (𝓝 x) ∧
  Tendsto (fun n => ((a n).hi : ℝ)) atTop (𝓝 x)

def pt (x : ℚ) : Box := ⟨x,x⟩
def plus (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def minus (a b : Box) : Box := ⟨a.lo - b.hi, a.hi - b.lo⟩
def lower (a b : Box) : Box := ⟨min a.lo b.lo, min a.hi b.hi⟩
def upper (a b : Box) : Box := ⟨max a.lo b.lo, max a.hi b.hi⟩
def times (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def recip (a : Box) : Box := ⟨a.hi⁻¹,a.lo⁻¹⟩
def divide (a b : Box) := a.times b.recip
def total {ι : Type} (s : Finset ι) (f : ι → Box) : Box :=
  ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi⟩

theorem holds_pt (x : ℚ) : (pt x).Holds (x : ℝ) := ⟨le_rfl,le_rfl⟩
theorem tends_pt (x : ℚ) : Tends (fun _ => pt x) (x : ℝ) :=
  ⟨tendsto_const_nhds,tendsto_const_nhds⟩

#print axioms holds_pt
#print axioms tends_pt
end HilbertPolya.Spectral.GreedyCost.Box
