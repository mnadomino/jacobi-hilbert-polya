import Spectral.IntegralBoxes
import Spectral.SampleParameters

/-! One denominator for all samples at an order. Its exact mass is
strictly positive even when the lower rational endpoint is not. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Refinement
open GreedyCost GreedyCost.Box Filter Topology
variable {q J l : ℕ}

def denominator (q J l d : ℕ) :=
  Normal.integralBox (bound q l) (floorV J l) d (massL q l d) (massR q l d) (twoV q J l d)

def numerator (q J l d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) :=
  Normal.integralBox (bound q l) (floorV J l) d (endL q J l d r k) (endR q J l d r k)
    (twoV q J l d)

def sampleBox (q J l d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) :=
  (numerator q J l d r k).divide (denominator q J l d)

private theorem ends {x : Box} {M : ℚ} (h : |x.lo| ≤ M ∧ |x.hi| ≤ M) :
    -M ≤ x.lo ∧ x.hi ≤ M := ⟨(abs_le.mp h.1).1,(abs_le.mp h.2).2⟩

theorem mass_positive (hq : q.Prime) (hl : 0 < l) :
    0 < Normal.mass (Normal.variance q J l) (Normal.radius q l) := by
  have hp := Real.log_pos (show 1 < (q:ℝ) by exact_mod_cast hq.one_lt)
  have hr : 0 < Normal.radius q l := by unfold Normal.radius; positivity
  exact intervalIntegral.integral_pos (by linarith) (Normal.continuous _).continuousOn
    (fun _ _ => (Real.exp_pos _).le) ⟨0,⟨by linarith,hr.le⟩,Real.exp_pos _⟩

section
variable (hq : q.Prime) (hp : 1 ≤ Real.log q) (hl : 0 < l)
include hq hp hl

private theorem massData (d : ℕ) :
    Normal.Data (bound q l) (floorV J l) (massL q l d) (massR q l d) (twoV q J l d)
      (-Normal.radius q l) (Normal.radius q l) (Normal.variance q J l) :=
  ⟨floorV_pos J hl,twoV_holds hq hp d,massL_holds hq d,massR_holds hq d,twoV_lo q J l d,
    ends (massL_bounds hq d),ends (massR_bounds hq d)⟩

private theorem sampleData (r : Fin (cellCount q J l)) (k : ℤ) (d : ℕ) :
    Normal.Data (bound q l) (floorV J l) (endL q J l d r k) (endR q J l d r k)
      (twoV q J l d) (Normal.clip (Normal.radius q l) (mid q J l r k - Real.log q))
      (Normal.clip (Normal.radius q l) (mid q J l r k)) (Normal.variance q J l) :=
  ⟨floorV_pos J hl,twoV_holds hq hp d,endL_holds hq d r k,endR_holds hq d r k,twoV_lo q J l d,
    ends (endL_bounds hq d r k),ends (endR_bounds hq d r k)⟩

theorem massBox_valid (d : ℕ) :
    (denominator q J l d).Holds (Normal.mass (Normal.variance q J l) (Normal.radius q l)) :=
  Normal.integral_valid (massData hq hp hl d) d

theorem massBox_tends :
    Tends (denominator q J l) (Normal.mass (Normal.variance q J l) (Normal.radius q l)) :=
  Normal.integral_tends (massData hq hp hl) (massL_tends hq) (massR_tends hq) (twoV_tends hq hp)

theorem guard_eventually : ∀ᶠ d in atTop, 0 < (denominator q J l d).lo := by
  have h := (massBox_tends (J := J) hq hp hl).1.eventually (lt_mem_nhds (mass_positive hq hl))
  exact h.mono fun d hd => Rat.cast_pos.mp hd

theorem sample_valid {d : ℕ}
    (guard : 0 < (denominator q J l d).lo ∨ (denominator q J l d).hi < 0)
    (r : Fin (cellCount q J l)) (k : ℤ) :
    (sampleBox q J l d r k).Holds (samples q J (distributed q (Normal.law q J)) l r k) := by
  rw [sample_eq]
  exact (Normal.integral_valid (sampleData hq hp hl r k d) d).divide
    (massBox_valid hq hp hl d) guard

theorem sample_tends (r : Fin (cellCount q J l)) (k : ℤ) :
    Tends (fun d => sampleBox q J l d r k)
      (samples q J (distributed q (Normal.law q J)) l r k) := by
  rw [sample_eq]
  have hn := Normal.integral_tends (A := fun d => endL q J l d r k)
    (B := fun d => endR q J l d r k) (V := twoV q J l) (sampleData hq hp hl r k)
    (endL_tends hq r k) (endR_tends hq r k) (twoV_tends hq hp)
  exact hn.divide (massBox_tends hq hp hl) (mass_positive hq hl).ne'

end
#print axioms mass_positive
#print axioms guard_eventually
#print axioms sample_valid
#print axioms sample_tends
end HilbertPolya.Spectral.PrimeBands.Refinement
