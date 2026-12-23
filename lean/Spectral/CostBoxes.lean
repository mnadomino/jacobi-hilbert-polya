import Spectral.CostExpansion
import Spectral.BoxOps
import Spectral.LogBox
import Spectral.LogLimits

/-! Detection §6.2. Evaluate every ordered pair of occurrences at the
same order. The supplied sample boxes keep the Gaussian denominator
check separate from evaluation of the cost. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Refinement
open GreedyCost (Box)

variable {q J l : ℕ}

private structure PieceBox where
  left : Box
  right : Box
  coefficient : Box

private def weightBox (n d : ℕ) : Box :=
  (Box.pt ((n : ℚ)⁻¹ - ((n : ℚ)⁻¹)^2)).times (logBox n d)

private def shiftedBox (q J l d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ)
    (n : ℕ) (c : Box) : PieceBox :=
  let P := logBox q d
  let T := (Box.pt ((2 * (J : ℚ) + 100) * l)).times P
  let a := P.divide (Box.pt (cellCount q J l))
  let offset := (Box.pt k).times P
  let ε := Box.pt (((((q : ℚ)^l)^J)^7)⁻¹)
  let x := ((Box.pt r.val).times a).plus offset
  let y := ((Box.pt (r.val + 1)).times a).plus offset
  ⟨((x.plus ε).plus T).minus (logBox n d),
   ((y.minus ε).plus T).minus (logBox n d), c⟩

private def rowBox (w : Fin (cellCount q J l) → ℤ → Box) (d : ℕ)
    (r : Fin (cellCount q J l)) (s : ↥(shifts l)) (k : Option ↥(shifts l))
    (n : ↥(primes q J l)) : PieceBox :=
  match k with
  | none => shiftedBox q J l d r s n (weightBox n d)
  | some a => shiftedBox q J l d r a n ((w r a).neg.times (weightBox n d))

private def trialBox (w : Fin (cellCount q J l) → ℤ → Box) (d : ℕ)
    (i : Fin (cellCount q J l)) (p : Prefix l i) (j : ↥(shifts l))
    (a : Occurrence q J l i) : PieceBox :=
  match a.1 with
  | none => rowBox w d i j a.2.1 a.2.2
  | some r => rowBox w d ⟨r.val, r.isLt.trans i.isLt⟩ (p r) a.2.1 a.2.2

private def pairBox (radius : Box) (a b : PieceBox) : Box :=
  let hi := radius.lower (a.right.lower b.right)
  let lo := radius.neg.upper (a.left.upper b.left)
  (a.coefficient.times b.coefficient).times ((hi.minus lo).upper (Box.pt 0))

/-- The current choice and its copy in the mean have different indices,
even when their shifted intervals agree. -/
def costBox (w : Fin (cellCount q J l) → ℤ → Box) (d : ℕ)
    (i : Fin (cellCount q J l)) (p : Prefix l i) (j : ↥(shifts l)) : Box :=
  let t := trialBox w d i p j
  let radius := (Box.pt l).times (logBox q d)
  Box.total Finset.univ fun a => Box.total Finset.univ fun b => pairBox radius (t a) (t b)

private def PieceBox.Holds (b : PieceBox) (t : CostPiece) : Prop :=
  b.left.Holds t.left ∧ b.right.Holds t.right ∧ b.coefficient.Holds t.coefficient

private theorem holds_log {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (logBox n d).Holds (Real.log n) := logBox_valid hn d

private theorem shiftedBox_valid (hq : q.Prime) (d : ℕ) (r : Fin (cellCount q J l))
    (k : ℤ) {n : ℕ} (hn : 0 < n) {b : Box} {c : ℝ} (hc : b.Holds c) :
    (shiftedBox q J l d r k n b).Holds (shiftedPiece q J l r k n c) := by
  have hP := holds_log hq.pos d
  have hN : 0 < cellCount q J l := Nat.zero_lt_of_lt r.isLt
  have ha := hP.divide (Box.holds_pt (cellCount q J l))
    (Or.inl (by change 0 < (cellCount q J l : ℚ); positivity))
  have ht := (Box.holds_pt ((2 * (J : ℚ) + 100) * l)).times hP
  have ho := (Box.holds_pt k).times hP
  have he := Box.holds_pt (((((q : ℚ)^l)^J)^7)⁻¹)
  have hx := ((Box.holds_pt r.val).times ha).plus ho
  have hy := ((Box.holds_pt (r.val + 1)).times ha).plus ho
  have hl := ((hx.plus he).plus ht).minus (holds_log hn d)
  have hr := ((hy.minus he).plus ht).minus (holds_log hn d)
  push_cast at hl hr
  exact ⟨hl, hr, hc⟩

section Valid
variable {w : Fin (cellCount q J l) → ℤ → Box} {d : ℕ}

private theorem rowBox_valid (hq : q.Prime)
    (hw : ∀ r k, (w r k).Holds (samples q J (distributed q (Normal.law q J)) l r k))
    (r : Fin (cellCount q J l)) (s : ↥(shifts l)) (k : Option ↥(shifts l))
    (n : ↥(primes q J l)) :
    (rowBox w d r s k n).Holds (rowPiece q J l r s k n) := by
  have hn := (mem_primes.mp n.property).1.pos
  have hf := Box.holds_pt ((n.val : ℚ)⁻¹ - ((n.val : ℚ)⁻¹)^2)
  push_cast at hf
  have hb : (weightBox n d).Holds (weight n) := hf.times (holds_log hn d)
  cases k with
  | none => exact shiftedBox_valid hq d r s hn hb
  | some a => exact shiftedBox_valid hq d r a hn ((hw r a).neg.times hb)

/-- Valid at every order where the supplied sample enclosures hold,
including the first order that passes the refinement test. -/
theorem costBox_valid (hq : q.Prime)
    (hw : ∀ r k, (w r k).Holds (samples q J (distributed q (Normal.law q J)) l r k))
    (i : Fin (cellCount q J l)) (p : Prefix l i) (j : ↥(shifts l)) :
    (costBox w d i p j).Holds (cost q J l i p j) := by
  have ht (a : Occurrence q J l i) :
      (trialBox w d i p j a).Holds (trialPiece q J l i p j a) := by
    rcases a with ⟨_ | r,k,n⟩
    · exact rowBox_valid hq hw i j k n
    · exact rowBox_valid hq hw ⟨r.val, r.isLt.trans i.isLt⟩ (p r) k n
  have hD := (Box.holds_pt l).times (holds_log hq.pos d)
  have hz := Box.holds_pt 0
  push_cast at hD hz
  rw [cost_eq_sum hq]
  unfold costBox
  refine Box.holds_total _ fun a _ => Box.holds_total _ fun b _ => ?_
  obtain ⟨la, ra, ca⟩ := ht a
  obtain ⟨lb, rb, cb⟩ := ht b
  have hi := hD.lower (ra.lower rb)
  have lo := hD.neg.upper (la.upper lb)
  exact (ca.times cb).times ((hi.minus lo).upper hz)

end Valid

private def PieceBox.Tends (b : ℕ → PieceBox) (t : CostPiece) : Prop :=
  Box.Tends (fun d => (b d).left) t.left ∧
  Box.Tends (fun d => (b d).right) t.right ∧
  Box.Tends (fun d => (b d).coefficient) t.coefficient

private theorem shiftedBox_tends (hq : q.Prime) (r : Fin (cellCount q J l))
    (k : ℤ) {n : ℕ} (hn : 0 < n) {b : ℕ → Box} {c : ℝ} (hc : Box.Tends b c) :
    PieceBox.Tends (fun d => shiftedBox q J l d r k n (b d))
      (shiftedPiece q J l r k n c) := by
  have hP := logBox_tends hq.pos
  have hN : 0 < cellCount q J l := Nat.zero_lt_of_lt r.isLt
  have ha := hP.divide (Box.tends_pt (cellCount q J l)) (by positivity)
  have ht := (Box.tends_pt ((2 * (J : ℚ) + 100) * l)).times hP
  have ho := (Box.tends_pt k).times hP
  have he := Box.tends_pt (((((q : ℚ)^l)^J)^7)⁻¹)
  have hx := ((Box.tends_pt r.val).times ha).plus ho
  have hy := ((Box.tends_pt (r.val + 1)).times ha).plus ho
  have hl := ((hx.plus he).plus ht).minus (logBox_tends hn)
  have hr := ((hy.minus he).plus ht).minus (logBox_tends hn)
  push_cast at hl hr
  exact ⟨hl, hr, hc⟩

section Limits
variable {w : ℕ → Fin (cellCount q J l) → ℤ → Box}

private theorem rowBox_tends (hq : q.Prime)
    (hw : ∀ r k, Box.Tends (fun d => w d r k)
      (samples q J (distributed q (Normal.law q J)) l r k))
    (r : Fin (cellCount q J l)) (s : ↥(shifts l)) (k : Option ↥(shifts l))
    (n : ↥(primes q J l)) :
    PieceBox.Tends (fun d => rowBox (w d) d r s k n) (rowPiece q J l r s k n) := by
  have hn := (mem_primes.mp n.property).1.pos
  have hf := Box.tends_pt ((n.val : ℚ)⁻¹ - ((n.val : ℚ)⁻¹)^2)
  push_cast at hf
  have hb : Box.Tends (weightBox n) (weight n) := hf.times (logBox_tends hn)
  cases k with
  | none => exact shiftedBox_tends hq r s hn hb
  | some a => exact shiftedBox_tends hq r a hn ((hw r a).neg.times hb)

/-- Both endpoints converge for every fixed prefix and trial shift.
Only pointwise convergence of the sample boxes is required. -/
theorem costBox_tends (hq : q.Prime)
    (hw : ∀ r k, Box.Tends (fun d => w d r k)
      (samples q J (distributed q (Normal.law q J)) l r k))
    (i : Fin (cellCount q J l)) (p : Prefix l i) (j : ↥(shifts l)) :
    Box.Tends (fun d => costBox (w d) d i p j) (cost q J l i p j) := by
  have ht (a : Occurrence q J l i) :
      PieceBox.Tends (fun d => trialBox (w d) d i p j a) (trialPiece q J l i p j a) := by
    rcases a with ⟨_ | r,k,n⟩
    · exact rowBox_tends hq hw i j k n
    · exact rowBox_tends hq hw ⟨r.val, r.isLt.trans i.isLt⟩ (p r) k n
  have hD := (Box.tends_pt l).times (logBox_tends hq.pos)
  have hz := Box.tends_pt 0
  push_cast at hD hz
  rw [cost_eq_sum hq]
  unfold costBox
  refine Box.tends_total _ fun a _ => Box.tends_total _ fun b _ => ?_
  obtain ⟨la, ra, ca⟩ := ht a
  obtain ⟨lb, rb, cb⟩ := ht b
  have hi := hD.lower (ra.lower rb)
  have lo := hD.neg.upper (la.upper lb)
  exact (ca.times cb).times ((hi.minus lo).upper hz)

end Limits

#check costBox
#check costBox_valid
#check costBox_tends
#print axioms costBox
#print axioms costBox_valid
#print axioms costBox_tends

end HilbertPolya.Spectral.PrimeBands.Refinement
