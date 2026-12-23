import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Detection §6.1. Finite greedy selection with exact weighted means.
The interval routine is a parameter. Its correctness is required only
at the states visited by the recursion. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.GreedyCost

variable {ι E : Type*} {n : ℕ} {η : ℝ}

structure Box where
  lo : ℚ
  hi : ℚ

def Box.mid (b : Box) : ℚ := (b.lo + b.hi) / 2

def Box.Encloses (b : Box) (x η : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x ∧ x ≤ b.hi ∧ (b.hi : ℝ) - b.lo ≤ η

theorem exists_box (x : ℝ) (hη : 0 < η) : ∃ b : Box, b.Encloses x η := by
  obtain ⟨l, hl, hl'⟩ := exists_rat_btwn (show x - η / 2 < x by linarith)
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (show x < x + η / 2 by linarith)
  exact ⟨⟨l, u⟩, hl'.le, hu.le, show (u : ℝ) - l ≤ η by linarith⟩

theorem Box.compare {a b : Box} {x y : ℝ} (ha : a.Encloses x η)
    (hb : b.Encloses y η) (hm : a.mid ≤ b.mid) : x ≤ y + η := by
  have h : (a.mid : ℝ) ≤ b.mid := Rat.cast_le.mpr hm
  unfold mid at h
  push_cast at h
  linarith only [ha.2.1, ha.2.2, hb.1, hb.2.2, h]

variable [Fintype ι]

section Choice
variable [LinearOrder ι] [Nonempty ι]

private def winners (b : ι → Box) : Finset ι :=
  Finset.univ.filter fun i => ∀ j, (b i).mid ≤ (b j).mid

omit [LinearOrder ι] in
private theorem winners_nonempty (b : ι → Box) : (winners b).Nonempty := by
  obtain ⟨i, hi, h⟩ := Finset.exists_min_image Finset.univ (fun j => (b j).mid)
    Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, fun j => h j (Finset.mem_univ j)⟩⟩

/-- The least minimizer among all indices, including those of weight zero. -/
def pick (b : ι → Box) : ι := (winners b).min' (winners_nonempty b)

theorem pick_min (b : ι → Box) (j : ι) : (b (pick b)).mid ≤ (b j).mid :=
  (Finset.mem_filter.mp ((winners b).min'_mem (winners_nonempty b))).2 j

theorem pick_le (b : ι → Box) (j : ι) (h : (b j).mid = (b (pick b)).mid) :
    pick b ≤ j := by
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => h.le.trans (pick_min b k)⟩

end Choice

noncomputable section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mean (w : ι → ℝ) (x : ι → E) : E := ∑ j, w j • x j

def cost (w : ι → ℝ) (x : ι → E) (s : E) (j : ι) : ℝ :=
  ‖s + (x j - mean w x)‖ ^ 2

/-- The cross term vanishes for every prior state. -/
theorem average (w : ι → ℝ) (x : ι → E) (s : E) (hw : ∑ j, w j = 1) :
    ∑ j, w j * cost w x s j =
      ‖s‖ ^ 2 + ∑ j, w j * ‖x j - mean w x‖ ^ 2 := by
  have center : ∑ j, w j • (x j - mean w x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    exact sub_self (mean w x)
  have cross : ∑ j, w j * inner ℝ s (x j - mean w x) = 0 := by
    simp only [← real_inner_smul_right, ← inner_sum, center, inner_zero_right]
  simp only [cost, norm_add_sq_real, mul_add, mul_left_comm (w _) (2 : ℝ),
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw, cross,
    one_mul, mul_zero, add_zero]

theorem variance (w : ι → ℝ) (x : ι → E) (hw : ∑ j, w j = 1) :
    ∑ j, w j * ‖x j - mean w x‖ ^ 2 =
      (∑ j, w j * ‖x j‖ ^ 2) - ‖mean w x‖ ^ 2 := by
  have h := average w x (mean w x) hw
  simp only [cost, add_sub_cancel] at h
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h.symm)

theorem step {w : ι → ℝ} {x : ι → E} {s : E} {b : ι → Box} {k : ι}
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hc : ∀ j, (b j).Encloses (cost w x s j) η)
    (hk : ∀ j, (b k).mid ≤ (b j).mid) :
    cost w x s k ≤ ‖s‖ ^ 2 + (∑ j, w j * ‖x j - mean w x‖ ^ 2) + η := by
  have h : ∑ j, w j * cost w x s k ≤ ∑ j, w j * (cost w x s j + η) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Box.compare (hc k) (hc j) (hk j)) (hw j)
  rw [← Finset.sum_mul, ht, one_mul] at h
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht, one_mul,
    average w x s ht] at h
  exact h

private theorem telescope {G : Type*} [AddCommGroup G] (f : Fin (n + 1) → G)
    (hz : f 0 = 0) : ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [hz, zero_add, add_comm] at h
  rw [Finset.sum_sub_distrib, h, add_sub_cancel_right]

variable (w : Fin n → ι → ℝ) (x : Fin n → ι → E)

/-- A certificate for any supplied run. Ties may be broken arbitrarily here. -/
theorem run_variance (s : Fin (n + 1) → E) (k : Fin n → ι) (b : Fin n → ι → Box)
    (hw : ∀ i j, 0 ≤ w i j) (ht : ∀ i, ∑ j, w i j = 1)
    (hz : s 0 = 0)
    (hs : ∀ i : Fin n, s i.succ = s i.castSucc + (x i (k i) - mean (w i) (x i)))
    (hc : ∀ i j, (b i j).Encloses (cost (w i) (x i) (s i.castSucc) j) η)
    (hk : ∀ i j, (b i (k i)).mid ≤ (b i j).mid) :
    ‖(∑ i, x i (k i)) - ∑ i, mean (w i) (x i)‖ ^ 2 ≤
      n * η + ∑ i, ∑ j, w i j * ‖x i j - mean (w i) (x i)‖ ^ 2 := by
  have total := telescope s hz
  simp only [hs, add_sub_cancel_left, Finset.sum_sub_distrib] at total
  have inc (i : Fin n) : ‖s i.succ‖ ^ 2 - ‖s i.castSucc‖ ^ 2 ≤
      η + ∑ j, w i j * ‖x i j - mean (w i) (x i)‖ ^ 2 := by
    rw [hs]
    have h := step (hw i) (ht i) (hc i) (hk i)
    unfold cost at h
    linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => inc i
  rw [telescope (fun t => ‖s t‖ ^ 2) (by simp [hz]), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [total]
  exact h

variable [LinearOrder ι] [Nonempty ι] (boxes : Fin n → E → ι → Box)

/-- Each row sees the accumulated exact error from the preceding rows. -/
def state : Fin (n + 1) → E :=
  Fin.induction (motive := fun _ => E) 0 fun i s =>
    s + (x i (pick (boxes i s)) - mean (w i) (x i))

def selected (i : Fin n) : ι := pick (boxes i (state w x boxes i.castSucc))

def Valid (η : ℝ) : Prop :=
  ∀ i : Fin n, ∀ j, (boxes i (state w x boxes i.castSucc) j).Encloses
    (cost (w i) (x i) (state w x boxes i.castSucc) j) η

/-- Abstract existence only. An arithmetic implementation supplies its own boxes. -/
theorem exists_valid (hη : 0 < η) : ∃ b, Valid w x b η := by
  let b : Fin n → E → ι → Box := fun i s j =>
    (exists_box (cost (w i) (x i) s j) hη).choose
  exact ⟨b, fun i j =>
    (exists_box (cost (w i) (x i) (state w x b i.castSucc) j) hη).choose_spec⟩

theorem greedy_variance (hw : ∀ i j, 0 ≤ w i j) (ht : ∀ i, ∑ j, w i j = 1)
    (hc : Valid w x boxes η) :
    ‖(∑ i, x i (selected w x boxes i)) - ∑ i, mean (w i) (x i)‖ ^ 2 ≤
      n * η + ∑ i, ∑ j, w i j * ‖x i j - mean (w i) (x i)‖ ^ 2 := by
  refine run_variance w x (state w x boxes) (selected w x boxes)
    (fun i => boxes i (state w x boxes i.castSucc)) hw ht ?_ ?_ hc (fun i => pick_min _)
  · rfl
  · intro i
    unfold selected state
    rw [Fin.induction_succ]

theorem greedy_bound (hw : ∀ i j, 0 ≤ w i j) (ht : ∀ i, ∑ j, w i j = 1)
    (hc : Valid w x boxes η) :
    ‖(∑ i, x i (selected w x boxes i)) - ∑ i, mean (w i) (x i)‖ ^ 2 ≤
      n * η + ∑ i, ∑ j, w i j * ‖x i j‖ ^ 2 := by
  refine (greedy_variance w x boxes hw ht hc).trans (add_le_add_right ?_ _)
  exact Finset.sum_le_sum fun i _ =>
    (variance (w i) (x i) (ht i)).le.trans (sub_le_self _ (sq_nonneg _))

end

#check pick_min
#check pick_le
#check exists_valid
#check step
#check run_variance
#check greedy_bound
#print axioms pick_min
#print axioms pick_le
#print axioms exists_valid
#print axioms step
#print axioms run_variance
#print axioms greedy_variance
#print axioms greedy_bound
end HilbertPolya.Spectral.GreedyCost
