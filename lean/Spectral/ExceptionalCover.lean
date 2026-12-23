import Spectral.ClosedPieces

/-! Detection §6.1. Form the cuts from the very same finite sum that
occurs in LengthBound. Each prime contributes at most two cuts per cell. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

variable {q J l : ℕ}

def exceptional (s : Selection q J) (l : ℕ) :=
  {u ∈ bandDomain q J l | Real.log q + 6 * Real.log (bandM q J l) / bandM q J l ≤
    selected s l u}

theorem nonnegative_weight {p : ℕ} (hp : p.Prime) : 0 ≤ weight p := by
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h' := inv_le_one_of_one_le₀ h
  unfold weight
  refine mul_nonneg (sub_nonneg.mpr ?_) (Real.log_nonneg h)
  rw [sq]
  exact mul_le_of_le_one_right (by positivity) h'

theorem exceptional_cover (s : Selection q J) (hq : q.Prime) (l : ℕ) :
    ∃ p : Pieces (exceptional s l), (p.left.card : ℝ) ≤
      2 * (cellCount q J l : ℝ) * upper q J l + 1 + 4 * l * Real.log q := by
  let a := Real.log q / cellCount q J l
  let ε := (bandM q J l ^ 7)⁻¹
  let idx := Fin (cellCount q J l)
  let lo (z : idx × ℕ) := (z.1.val : ℝ) * a + s.shift l z.1 * Real.log q + ε -
    (Real.log z.2 - bandTime q J l)
  let hi (z : idx × ℕ) := ((z.1.val : ℝ)+1) * a + s.shift l z.1 * Real.log q - ε -
    (Real.log z.2 - bandTime q J l)
  let pairs := (Finset.univ : Finset idx) ×ˢ Finset.Icc 1 (upper q J l)
  let cuts := pairs.image lo ∪ pairs.image hi
  have hc : cuts.card ≤ 2 * cellCount q J l * upper q J l := by
    have h : pairs.card = cellCount q J l * upper q J l := by
      simp [pairs,idx,Nat.card_Icc]
    apply (Finset.card_union_le ..).trans
    apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
    rw [h, two_mul, add_mul]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hn := mul_nonneg (Nat.cast_nonneg l) (Real.log_nonneg hq')
  have sub : exceptional s l ⊆ Icc (-(l * Real.log q)) (l * Real.log q) := by
    rw [← bandDomain_eq (J := J) hq]
    exact fun _ h => h.1
  suffices ∃ p : Pieces (exceptional s l), (p.left.card : ℝ) ≤
      cuts.card + 1 + 2 * (l * Real.log q - -(l * Real.log q)) by
    obtain ⟨p,hp⟩ := this
    have hc' : (cuts.card : ℝ) ≤ 2 * (cellCount q J l : ℝ) * upper q J l := by
      exact_mod_cast hc
    exact ⟨p,by linarith⟩
  apply closed_pieces _ cuts (neg_le_self hn) sub
  intro x y gap hxy u hu he v hv
  refine ⟨by rw [bandDomain_eq hq]; exact hxy hv, he.2.trans ?_⟩
  apply Finset.sum_le_sum
  intro p hp
  by_cases h : p.Prime ∧ ∃ i, Real.log p - bandTime q J l + u ∈ cell s l i
  · rw [ite_eq_left h]
    obtain ⟨hpr,i,hiu⟩ := h
    have hm : (i,p) ∈ pairs := Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_Icc.mpr ⟨hpr.pos,Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)⟩⟩
    have hl := gap (lo (i,p)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
    have hr := gap (hi (i,p)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
    have huv : Real.log p - bandTime q J l + v ∈ cell s l i := by
      change _ ∈ Icc _ _ at hiu ⊢
      have hl' : lo (i,p) ≤ x := le_of_not_gt fun h' =>
        hl ⟨h',lt_of_le_of_lt (by dsimp [lo,a,ε]; linarith [hiu.1]) hu.2⟩
      have hr' : y ≤ hi (i,p) := le_of_not_gt fun h' =>
        hr ⟨lt_of_lt_of_le hu.1 (by dsimp [hi,a,ε]; linarith [hiu.2]),h'⟩
      dsimp [lo,hi,a,ε] at hl' hr'
      constructor <;> linarith [hv.1,hv.2]
    exact le_of_eq (ite_eq_left ⟨hpr,i,huv⟩).symm
  · rw [ite_eq_right h]
    split
    next h' => exact nonnegative_weight h'.1
    next => exact le_rfl

#check exceptional_cover
#print axioms nonnegative_weight
#print axioms exceptional_cover
end HilbertPolya.Spectral.PrimeBands
