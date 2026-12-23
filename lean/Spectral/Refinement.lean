import Spectral.TruncatedNormal

/-! Detection §§6.1–6.2. The interval evaluator supplies rational outputs
at the requested order, returning none when a denominator fails. The
search, tie rule and prefix recursion use only those outputs. Validity
for the exact integrals is a separate hypothesis used for certification. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Refinement
open MeasureTheory Filter
open GreedyCost (Box)

variable {q J l : ℕ}

abbrev Prefix (l : ℕ) {n : ℕ} (i : Fin n) := Fin i.val → ↥(shifts l)

structure Routine (q J l : ℕ) where
  eval : ∀ i : Fin (cellCount q J l), Prefix l i → ℕ → ↥(shifts l) → Option Box

def eta (q J l : ℕ) : ℚ := ((((q : ℚ)^l)^J)^4)⁻¹ / (2 * cellCount q J l)

theorem cast_eta (q J l : ℕ) : (eta q J l : ℝ) = tolerance q J l := by
  simp [eta, tolerance, bandM]

def accepts (ε : ℚ) : Option Box → Bool
  | none => false
  | some b => decide (b.hi - b.lo ≤ ε)

variable {A : Routine q J l}

/-- Convergence is pointwise in the prefix and candidate. No uniform
rate, nesting of boxes or monotonicity in the order is needed. -/
def Converges (A : Routine q J l) : Prop :=
  ∀ i p j, ∀ ε : ℚ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ b : Box, A.eval i p (2^k) j = some b ∧ b.hi - b.lo ≤ ε

abbrev Success (A : Routine q J l) (i : Fin (cellCount q J l)) (p : Prefix l i)
    (k : ℕ) : Prop :=
  ∀ j, accepts (eta q J l) (A.eval i p (2^k) j) = true

variable (hq : 0 < q) (hc : Converges A) (i : Fin (cellCount q J l)) (p : Prefix l i)

include hq hc in
theorem terminates : ∃ k, Success A i p k := by
  have hη : 0 < eta q J l := by unfold eta cellCount; positivity
  apply Eventually.exists (f := atTop)
  apply eventually_all.mpr
  intro j
  filter_upwards [hc i p j _ hη] with k hk
  obtain ⟨b,hb,hw⟩ := hk
  simp [hb, accepts, hw]

/-- The exponent of the first successful order 1, 2, 4, ... -/
def first (hq : 0 < q) (hc : Converges A) (i : Fin (cellCount q J l))
    (p : Prefix l i) : ℕ :=
  Nat.find (terminates hq hc i p)

theorem first_spec :
    Success A i p (first hq hc i p) ∧ ∀ k < first hq hc i p, ¬ Success A i p k :=
  ⟨Nat.find_spec (terminates hq hc i p), fun _ => Nat.find_min (terminates hq hc i p)⟩

private theorem present {ε : ℚ} {o : Option Box} (h : accepts ε o = true) :
    o.isSome = true := by
  cases o <;> simp_all [accepts]

def boxes (hq : 0 < q) (hc : Converges A) (i : Fin (cellCount q J l))
    (p : Prefix l i) (j : ↥(shifts l)) : Box :=
  (A.eval i p (2 ^ first hq hc i p) j).get (present ((first_spec hq hc i p).1 j))

theorem boxes_spec (j : ↥(shifts l)) :
    A.eval i p (2 ^ first hq hc i p) j = some (boxes hq hc i p j) ∧
    (boxes hq hc i p j).hi - (boxes hq hc i p j).lo ≤ eta q J l := by
  have he : A.eval i p (2 ^ first hq hc i p) j = some (boxes hq hc i p j) :=
    (Option.some_get _).symm
  refine ⟨he, ?_⟩
  have hw := (first_spec hq hc i p).1 j
  simpa only [he, accepts, decide_eq_true_eq] using hw

def step (hq : 0 < q) (hc : Converges A) (hl : 0 < l) (i : Fin (cellCount q J l))
    (p : Prefix l i) : ↥(shifts l) :=
  letI := shifts_nonempty hl
  GreedyCost.pick (boxes hq hc i p)

theorem least_midpoint (hl : 0 < l) (j : ↥(shifts l)) :
    let B := boxes hq hc i p
    let k := step hq hc hl i p
    (B k).mid ≤ (B j).mid ∧ ((B j).mid = (B k).mid → k ≤ j) := by
  let _ := shifts_nonempty hl
  exact ⟨GreedyCost.pick_min _ j, GreedyCost.pick_le _ j⟩

/-- The evaluator can access exactly the previous rows, in cell order. -/
def run (hq : 0 < q) (hc : Converges A) (hl : 0 < l)
    (i : Fin (cellCount q J l)) : ↥(shifts l) :=
  step hq hc hl i (fun r => run hq hc hl ⟨r.val, r.isLt.trans i.isLt⟩)
termination_by i.val
decreasing_by exact r.isLt

def prior (hq : 0 < q) (hc : Converges A) (hl : 0 < l)
    (i : Fin (cellCount q J l)) : Prefix l i :=
  fun r => run hq hc hl ⟨r.val, r.isLt.trans i.isLt⟩

theorem run_eq (hl : 0 < l) :
    run hq hc hl i = step hq hc hl i (prior hq hc hl i) := by
  rw [run]
  rfl

/-- Recompute the exact cost from the prefix, including all terms of each
row mean. The test on r is just a comparison of natural cell indices. -/
noncomputable def cost (q J l : ℕ) (i : Fin (cellCount q J l))
    (p : Prefix l i) (j : ↥(shifts l)) : ℝ :=
  let w := samples q J (distributed q (Normal.law q J)) l
  ∫ u in bandDomain q J l,
    ((∑ r : Fin (cellCount q J l), if hr : r.val < i.val then
      h q J l r (p ⟨r.val, hr⟩) u - rowMean q J l w r u else 0) +
      (h q J l i j u - rowMean q J l w i u)) ^ 2

/-- Successful denominator checks must give genuine enclosures even
at early orders. Convergence alone would not justify first success. -/
def Valid (A : Routine q J l) : Prop :=
  ∀ i p k j b, A.eval i p (2^(k : ℕ)) j = some b →
    (b.lo : ℝ) ≤ cost q J l i p j ∧ cost q J l i p j ≤ b.hi

theorem encloses (hv : Valid A) (j : ↥(shifts l)) :
    (boxes hq hc i p j).Encloses (cost q J l i p j) (tolerance q J l) := by
  obtain ⟨he, hw⟩ := boxes_spec hq hc i p j
  obtain ⟨h₁, h₂⟩ := hv _ _ _ _ _ he
  refine ⟨h₁, h₂, ?_⟩
  rw [← cast_eta]
  exact_mod_cast hw

/-- Read the previous indices directly from a proposed selection. -/
def history (b : Selection q J) (hl : 0 < l) (i : Fin (cellCount q J l)) : Prefix l i :=
  fun r =>
    let t : Fin (cellCount q J l) := ⟨r.val, r.isLt.trans i.isLt⟩
    ⟨b.shift l t, Finset.mem_Ico.mpr (b.bounds l hl t)⟩

/-- Specification on a selection, independent of the implementation of
the recursion. All boxes must come from the same first passing trial. -/
def Follows (A : Routine q J l) (b : Selection q J) : Prop :=
  ∃ hl : 0 < l, ∀ i : Fin (cellCount q J l),
    let p := history b hl i
    ∃ (k : ℕ) (B : ↥(shifts l) → Box),
      (∀ n < k, ¬ Success A i p n) ∧
      (∀ j, A.eval i p (2^k) j = some (B j) ∧ (B j).hi - (B j).lo ≤ eta q J l) ∧
      b.shift l i = pickedShift hl B

section Family
variable (F : ∀ l, Routine q J l) (start : ℕ)
    (conv : ∀ l, start ≤ l → 0 < l → Converges (F l))

/-- Use zero only at unused scales. The cutoff is explicit, so choosing
the family requires no extraction from an eventual quantifier. -/
def selection (hq : 0 < q) (F : ∀ l, Routine q J l) (start : ℕ)
    (conv : ∀ l, start ≤ l → 0 < l → Converges (F l)) : Selection q J where
  shift l i := if hl : start ≤ l ∧ 0 < l then
    (run hq (conv l hl.1 hl.2) hl.2 i).val else 0
  bounds l hl i := by
    split
    · exact Finset.mem_Ico.mp (run hq (conv l (by omega) hl) hl i).property
    · omega

theorem selection_shift (hs : start ≤ l) (hl : 0 < l) :
    (selection hq F start conv).shift l i = (run hq (conv l hs hl) hl i).val := by
  simp only [selection, dite_eq_left (And.intro hs hl)]

theorem follows (hs : start ≤ l) (hl : 0 < l) :
    Follows (F l) (selection hq F start conv) := by
  let c := conv l hs hl
  refine ⟨hl, fun r => ?_⟩
  have hist : history (selection hq F start conv) hl r = prior hq c hl r := by
    funext t
    apply Subtype.ext
    exact selection_shift hq ⟨t.val,t.isLt.trans r.isLt⟩ F start conv hs hl
  dsimp only
  rw [hist]
  refine ⟨_, _, (first_spec hq c r (prior hq c hl r)).2, boxes_spec hq c r _, ?_⟩
  rw [selection_shift hq r F start conv hs hl, run_eq]
  rfl

/-- Each trial at the retained prefix uses exactly the accumulated
state of this same selection. -/
theorem cost_prior (hs : start ≤ l) (hl : 0 < l) (j : ↥(shifts l)) :
    let w := samples q J (distributed q (Normal.law q J)) l
    cost q J l i (prior hq (conv l hs hl) hl i) j =
      ∫ u in bandDomain q J l,
        (prefixState (selection hq F start conv) l w i.castSucc u +
          (h q J l i j u - rowMean q J l w i u)) ^ 2 := by
  dsimp only [cost, prefixState, Fin.val_castSucc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  dsimp only
  rw [Finset.sum_filter]
  congr 2
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r.val < i.val
  · rw [dite_eq_left hr, ite_eq_left hr, selection_shift hq r F start conv hs hl]
    rfl
  · rw [dite_eq_right hr, ite_eq_right hr]

theorem certified_at (hs : start ≤ l) (hl : 0 < l) (hv : Valid (F l)) :
    Certified (selection hq F start conv) (Normal.law q J) l := by
  let c := conv l hs hl
  refine ⟨hl, fun r => boxes hq c r (prior hq c hl r), ?_, ?_⟩
  · intro r
    rw [selection_shift hq r F start conv hs hl, run_eq]
    rfl
  · intro r j
    rw [← cost_prior hq r F start conv hs hl j]
    exact encloses hq c _ _ hv j

theorem certified (hv : ∀ᶠ l in atTop, Valid (F l)) :
    ∀ᶠ l in atTop, Certified (selection hq F start conv) (Normal.law q J) l := by
  filter_upwards [eventually_ge_atTop start, eventually_gt_atTop 0, hv] with l hs hl h
  exact certified_at hq F start conv hs hl h

end Family

include hq in
theorem exists_selection (F : ∀ l, Routine q J l)
    (hc : ∀ᶠ l in atTop, Converges (F l)) (hv : ∀ᶠ l in atTop, Valid (F l)) :
    ∃ b : Selection q J, ∀ᶠ l in atTop, Follows (F l) b ∧ Certified b (Normal.law q J) l := by
  obtain ⟨start, hstart⟩ := eventually_atTop.mp hc
  let conv := fun l (hs : start ≤ l) (_ : 0 < l) => hstart l hs
  refine ⟨selection hq F start conv, ?_⟩
  filter_upwards [eventually_ge_atTop start, eventually_gt_atTop 0, hv] with l hs hl h
  exact ⟨follows hq F start conv hs hl, certified_at hq F start conv hs hl h⟩

#check first_spec
#check boxes_spec
#check least_midpoint
#check selection_shift
#check follows
#check cost_prior
#check certified
#check exists_selection
#print axioms first_spec
#print axioms boxes_spec
#print axioms least_midpoint
#print axioms run_eq
#print axioms selection
#print axioms follows
#print axioms cost_prior
#print axioms certified
#print axioms exists_selection

end HilbertPolya.Spectral.PrimeBands.Refinement
