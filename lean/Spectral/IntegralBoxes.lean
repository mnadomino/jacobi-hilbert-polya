import Spectral.SeriesTerm
import Spectral.BoxOps
import Spectral.BoxSeries

/-! Taylor intervals in the exact order of detection §6.2.
The cutoff grows at the same time as every input is refined. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Normal
open GreedyCost GreedyCost.Box Filter Topology MeasureTheory

def err (M c : ℚ) (d : ℕ) : ℚ :=
  2*M*(M^2/c)^(d+1)/(d+1).factorial

def integralBox (M c : ℚ) (d : ℕ) (A B V : Box) :=
  (total (Finset.range (d+1)) (termBox A B V)).plus ⟨-err M c d,err M c d⟩

variable {M c : ℚ} {a b v : ℝ}

theorem term_valid {A B V : Box} (ha : A.Holds a) (hb : B.Holds b)
    (hv : V.Holds (2*v)) (hp : 0 < V.lo) (k : ℕ) :
    (termBox A B V k).Holds (gaussianTerm v a b k) := by
  have h := (holds_pt ((-1:ℚ)^k)).times ((odd_holds hb k).minus (odd_holds ha k))
  push_cast at h
  exact h.divide (den_holds hv hp k) (Or.inl (by unfold denBox den; dsimp; positivity))

theorem term_tends {A B V : ℕ → Box} (ha : Tends A a) (hb : Tends B b)
    (hv : Tends V (2*v)) (hp : 0 < 2*v) (k : ℕ) :
    Tends (fun d => termBox (A d) (B d) (V d) k) (gaussianTerm v a b k) := by
  have h := (tends_pt ((-1:ℚ)^k)).times ((odd_tends hb k).minus (odd_tends ha k))
  push_cast at h
  exact h.divide (den_tends hv k) (by positivity)

structure Data (M c : ℚ) (A B V : Box) (a b v : ℝ) : Prop where
  pos : 0 < c
  hV : V.Holds (2*v)
  hA : A.Holds a
  hB : B.Holds b
  hv : c ≤ V.lo
  ha : -M ≤ A.lo ∧ A.hi ≤ M
  hb : -M ≤ B.lo ∧ B.hi ≤ M

variable {A B V : Box}

private theorem ordered {x : ℝ} (h : A.Holds x) : A.lo ≤ A.hi := by
  exact_mod_cast h.1.trans h.2

private theorem within {x : ℝ} (h : A.Holds x) (he : -M ≤ A.lo ∧ A.hi ≤ M) :
    |x| ≤ (M:ℝ) := by
  rw [abs_le]
  exact ⟨le_trans (by exact_mod_cast he.1) h.1,h.2.trans (by exact_mod_cast he.2)⟩

theorem integral_valid (h : Data M c A B V a b v) (d : ℕ) :
    (integralBox M c d A B V).Holds (∫ t in a..b, shape v t) := by
  have hs := holds_total (Finset.range (d+1)) (f := termBox A B V)
    (x := gaussianTerm v a b) (fun k _ =>
      term_valid h.hA h.hB h.hV (h.pos.trans_le h.hv) k)
  have he := gaussianIntegral_error (show 0 < (c:ℝ) by exact_mod_cast h.pos)
    ((show (c:ℝ) ≤ V.lo by exact_mod_cast h.hv).trans h.hV.1)
    (within h.hA h.ha) (within h.hB h.hb) (d+1)
  have hr : Holds ⟨-err M c d,err M c d⟩
      ((∫ t in a..b, shape v t) - ∑ k ∈ Finset.range (d+1), gaussianTerm v a b k) := by
    unfold Holds err
    dsimp
    push_cast
    exact abs_le.mp he
  simpa only [integralBox,add_sub_cancel] using hs.plus hr

theorem integral_tends {A B V : ℕ → Box} (h : ∀ d, Data M c (A d) (B d) (V d) a b v)
    (ha : Tends A a) (hb : Tends B b) (hv : Tends V (2*v)) :
    Tends (fun d => integralBox M c d (A d) (B d) (V d)) (∫ t in a..b, shape v t) := by
  have hc : 0 < (c:ℝ) := by exact_mod_cast (h 0).pos
  have hl : (c:ℝ) ≤ 2*v :=
    (show (c:ℝ) ≤ (V 0).lo by exact_mod_cast (h 0).hv).trans (h 0).hV.1
  have hs := gaussianIntegral_hasSum hc hl (within (h 0).hA (h 0).ha) (within (h 0).hB (h 0).hb)
  have hg := gaussianMajorant_summable M c
  have e := tends_series (f := fun d => termBox (A d) (B d) (V d))
    (term_tends ha hb hv (hc.trans_le hl)) (fun d k =>
      termBox_bound (h d).pos (h d).hv (ordered (h d).hV)
        ⟨(h d).ha.1,ordered (h d).hA,(h d).ha.2⟩
        ⟨(h d).hb.1,ordered (h d).hB,(h d).hb.2⟩ k) hs hg
  have he : Tendsto (fun d => (err M c d : ℝ)) atTop (𝓝 0) := by
    unfold err
    push_cast
    exact hg.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hr : Tends (fun d => ⟨-err M c d,err M c d⟩) 0 := by
    exact ⟨by simpa only [Rat.cast_neg,neg_zero] using he.neg,he⟩
  simpa only [integralBox,add_zero] using e.plus hr

#print axioms integral_valid
#print axioms integral_tends
end HilbertPolya.Spectral.PrimeBands.Normal
