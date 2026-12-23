import Spectral.BoxOps
import Spectral.LogLimits
import Spectral.CostExpansion

/-! Detection §6.2. Rational inputs for the two Gaussian integrals.
All occurrences of P use the same logBox at a given order. Clipping a
translated midpoint is an interval operation, followed by intersection
with the fixed Taylor bound. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Refinement
open GreedyCost (Box)
open GreedyCost.Box (pt holds_pt tends_pt Holds Tends)

variable {q J l : ℕ}

def bound (q l : ℕ) : ℚ := (l : ℚ) * q

private def lambdaQ (J : ℕ) : ℚ := (1 / (2 * (J : ℚ) + 100))^2 / 200

def floorV (J l : ℕ) : ℚ := 2 * lambdaQ J * (2 * J + 100) * l

private def rawV (q J l d : ℕ) : Box :=
  let T := (pt ((2 * (J : ℚ) + 100) * l)).times (logBox q d)
  (pt 2).times ((pt (lambdaQ J)).times T)

def twoV (q J l d : ℕ) : Box :=
  let a := rawV q J l d
  ⟨max (floorV J l) a.lo, a.hi⟩

private def rad (q l d : ℕ) : Box :=
  ((pt l).times (logBox q d)).divide (pt 3)

private def midpoint (q J l d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) : Box :=
  let P := logBox q d
  let a := P.divide (pt (cellCount q J l))
  ((pt (r.val + 1/2)).times a).plus ((pt k).times P)

private def clipped (R t : Box) : Box := R.neg.upper (t.lower R)

private def cut (B : ℚ) (a : Box) : Box := ⟨max (-B) a.lo, min a.hi B⟩

def endL (q J l d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) : Box :=
  cut (bound q l) (clipped (rad q l d) ((midpoint q J l d r k).minus (logBox q d)))

def endR (q J l d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) : Box :=
  cut (bound q l) (clipped (rad q l d) (midpoint q J l d r k))

def massL (q l d : ℕ) : Box := cut (bound q l) (rad q l d).neg

def massR (q l d : ℕ) : Box := cut (bound q l) (rad q l d)

theorem bound_nonneg (q l : ℕ) : 0 ≤ bound q l := by unfold bound; positivity

theorem floorV_pos (J : ℕ) (hl : 0 < l) : 0 < floorV J l := by
  unfold floorV lambdaQ
  positivity

theorem twoV_lo (q J l d : ℕ) : floorV J l ≤ (twoV q J l d).lo := le_max_left _ _

private theorem cast_lambdaQ (J : ℕ) : (lambdaQ J : ℝ) = bandVariance J := by
  simp [lambdaQ, bandVariance, deficitKappa]

private theorem floor_le (hq : q.Prime) (hp : 1 ≤ Real.log q) :
    (floorV J l : ℝ) ≤ 2 * Normal.variance q J l := by
  rw [Normal.variance, time_eq hq]
  simp only [floorV, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, cast_lambdaQ]
  have h := le_mul_of_one_le_right (show 0 ≤ 2 * bandVariance J * (2 * (J : ℝ) + 100) * l from
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (bandVariance_pos J).le)
      (by positivity)) (by positivity)) hp
  simpa only [mul_assoc] using h

private theorem radius_bound (hq : q.Prime) :
    |Normal.radius q l| ≤ (bound q l : ℝ) := by
  have h : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  simp only [Normal.radius, bound, Rat.cast_mul, Rat.cast_natCast, abs_of_nonneg
    (show 0 ≤ (l : ℝ) * Real.log q / 3 by positivity)]
  exact (div_le_self (by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos h]) (by positivity))

private theorem clip_bound (hq : q.Prime) (x : ℝ) :
    |Normal.clip (Normal.radius q l) x| ≤ (bound q l : ℝ) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (radius_bound (l := l) hq)
  exact abs_le.mpr ⟨le_max_of_le_left (neg_le_neg h₂),
    max_le (neg_le.mp h₁) ((min_le_right _ _).trans h₂)⟩

private theorem log_holds (hq : q.Prime) (d : ℕ) : (logBox q d).Holds (Real.log q) :=
  logBox_valid hq.pos d

theorem twoV_holds (hq : q.Prime) (hp : 1 ≤ Real.log q) (d : ℕ) :
    (twoV q J l d).Holds (2 * Normal.variance q J l) := by
  have h : (rawV q J l d).Holds (2 * Normal.variance q J l) := by
    rw [Normal.variance, time_eq hq]
    simpa only [rawV, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat,
      cast_lambdaQ] using (holds_pt 2).times ((holds_pt (lambdaQ J)).times
        ((holds_pt ((2 * (J : ℚ) + 100) * l)).times (log_holds hq d)))
  simp only [twoV, Holds, Rat.cast_max]
  exact ⟨max_le (floor_le hq hp) h.1, h.2⟩

theorem twoV_tends (hq : q.Prime) (hp : 1 ≤ Real.log q) :
    Tends (twoV q J l) (2 * Normal.variance q J l) := by
  have h : Tends (rawV q J l) (2 * Normal.variance q J l) := by
    rw [Normal.variance, time_eq hq]
    unfold rawV
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat,
      cast_lambdaQ] using (tends_pt 2).times ((tends_pt (lambdaQ J)).times
        ((tends_pt ((2 * (J : ℚ) + 100) * l)).times (logBox_tends hq.pos)))
  have hm := (tends_pt (floorV J l)).upper h
  rw [max_eq_right (floor_le hq hp)] at hm
  exact ⟨hm.1, h.2⟩

private theorem rad_holds (hq : q.Prime) (d : ℕ) :
    (rad q l d).Holds (Normal.radius q l) := by
  simpa only [rad, Normal.radius, Rat.cast_natCast, Rat.cast_ofNat] using
    ((holds_pt l).times (log_holds hq d)).divide (holds_pt 3) (by norm_num [pt])

private theorem rad_tends (hq : q.Prime) :
    Tends (rad q l) (Normal.radius q l) := by
  unfold rad
  simpa only [Normal.radius, Rat.cast_natCast, Rat.cast_ofNat] using
    ((tends_pt l).times (logBox_tends hq.pos)).divide (tends_pt 3) (by norm_num)

private theorem midpoint_holds (hq : q.Prime) (d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) :
    (midpoint q J l d r k).Holds (mid q J l r k) := by
  have ha := (log_holds hq d).divide (holds_pt (cellCount q J l))
    (Or.inl (by change 0 < (cellCount q J l : ℚ); exact_mod_cast Nat.zero_lt_of_lt r.isLt))
  simpa only [midpoint, mid, mesh, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_intCast] using
    ((holds_pt (r.val + 1/2)).times ha).plus ((holds_pt k).times (log_holds hq d))

private theorem midpoint_tends (hq : q.Prime) (r : Fin (cellCount q J l)) (k : ℤ) :
    Tends (fun d => midpoint q J l d r k) (mid q J l r k) := by
  have ha := (logBox_tends hq.pos).divide (tends_pt (cellCount q J l))
    (by exact_mod_cast (Nat.zero_lt_of_lt r.isLt).ne')
  simpa only [midpoint, mid, mesh, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_intCast] using
    ((tends_pt (r.val + 1/2)).times ha).plus ((tends_pt k).times (logBox_tends hq.pos))

private theorem cut_holds {B : ℚ} {a : Box} {x : ℝ} (h : a.Holds x) (hx : |x| ≤ (B : ℝ)) :
    (cut B a).Holds x := by
  simp only [Holds, cut, Rat.cast_max, Rat.cast_neg, Rat.cast_min]
  exact ⟨max_le (abs_le.mp hx).1 h.1, le_min h.2 (abs_le.mp hx).2⟩

private theorem cut_tends {B : ℚ} {a : ℕ → Box} {x : ℝ} (h : Tends a x) (hx : |x| ≤ (B : ℝ)) :
    Tends (fun d => cut B (a d)) x := by
  have hl := (tends_pt B).neg.upper h
  have hr := h.lower (tends_pt B)
  rw [max_eq_right (abs_le.mp hx).1] at hl
  rw [min_eq_left (abs_le.mp hx).2] at hr
  exact ⟨hl.1, hr.2⟩

private theorem cut_bounds {B : ℚ} {a : Box} {x : ℝ} (h : (cut B a).Holds x) :
    |(cut B a).lo| ≤ B ∧ |(cut B a).hi| ≤ B := by
  have hle : (cut B a).lo ≤ (cut B a).hi := Rat.cast_le.mp (h.1.trans h.2)
  have hl : -B ≤ (cut B a).lo := le_max_left _ _
  have hr : (cut B a).hi ≤ B := min_le_right _ _
  exact ⟨abs_le.mpr ⟨hl, hle.trans hr⟩, abs_le.mpr ⟨hl.trans hle, hr⟩⟩

private theorem clipped_holds (hq : q.Prime) {d : ℕ} {a : Box} {x : ℝ} (ha : a.Holds x) :
    (cut (bound q l) (clipped (rad q l d) a)).Holds (Normal.clip (Normal.radius q l) x) :=
  cut_holds ((rad_holds hq d).neg.upper (ha.lower (rad_holds hq d))) (clip_bound hq x)

private theorem clipped_tends (hq : q.Prime) {a : ℕ → Box} {x : ℝ} (ha : Tends a x) :
    Tends (fun d => cut (bound q l) (clipped (rad q l d) (a d)))
      (Normal.clip (Normal.radius q l) x) :=
  cut_tends ((rad_tends hq).neg.upper (ha.lower (rad_tends hq))) (clip_bound hq x)

theorem endL_holds (hq : q.Prime) (d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) :
    (endL q J l d r k).Holds (Normal.clip (Normal.radius q l) (mid q J l r k - Real.log q)) :=
  clipped_holds hq ((midpoint_holds hq d r k).minus (log_holds hq d))

theorem endL_tends (hq : q.Prime) (r : Fin (cellCount q J l)) (k : ℤ) :
    Tends (fun d => endL q J l d r k)
      (Normal.clip (Normal.radius q l) (mid q J l r k - Real.log q)) :=
  clipped_tends hq ((midpoint_tends hq r k).minus (logBox_tends hq.pos))

theorem endR_holds (hq : q.Prime) (d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) :
    (endR q J l d r k).Holds (Normal.clip (Normal.radius q l) (mid q J l r k)) :=
  clipped_holds hq (midpoint_holds hq d r k)

theorem endR_tends (hq : q.Prime) (r : Fin (cellCount q J l)) (k : ℤ) :
    Tends (fun d => endR q J l d r k) (Normal.clip (Normal.radius q l) (mid q J l r k)) :=
  clipped_tends hq (midpoint_tends hq r k)

theorem massL_holds (hq : q.Prime) (d : ℕ) :
    (massL q l d).Holds (-Normal.radius q l) :=
  cut_holds (rad_holds hq d).neg (by rw [abs_neg]; exact radius_bound hq)

theorem massL_tends (hq : q.Prime) :
    Tends (massL q l) (-Normal.radius q l) :=
  cut_tends (rad_tends hq).neg (by rw [abs_neg]; exact radius_bound hq)

theorem massR_holds (hq : q.Prime) (d : ℕ) :
    (massR q l d).Holds (Normal.radius q l) :=
  cut_holds (rad_holds hq d) (radius_bound hq)

theorem massR_tends (hq : q.Prime) :
    Tends (massR q l) (Normal.radius q l) :=
  cut_tends (rad_tends hq) (radius_bound hq)

theorem endL_bounds (hq : q.Prime) (d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) :
    |(endL q J l d r k).lo| ≤ bound q l ∧ |(endL q J l d r k).hi| ≤ bound q l :=
  cut_bounds (endL_holds hq d r k)

theorem endR_bounds (hq : q.Prime) (d : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) :
    |(endR q J l d r k).lo| ≤ bound q l ∧ |(endR q J l d r k).hi| ≤ bound q l :=
  cut_bounds (endR_holds hq d r k)

theorem massL_bounds (hq : q.Prime) (d : ℕ) :
    |(massL q l d).lo| ≤ bound q l ∧ |(massL q l d).hi| ≤ bound q l :=
  cut_bounds (massL_holds hq d)

theorem massR_bounds (hq : q.Prime) (d : ℕ) :
    |(massR q l d).lo| ≤ bound q l ∧ |(massR q l d).hi| ≤ bound q l :=
  cut_bounds (massR_holds hq d)

#check bound_nonneg
#print axioms bound_nonneg
#check floorV_pos
#print axioms floorV_pos
#check twoV_lo
#print axioms twoV_lo
#check twoV_holds
#print axioms twoV_holds
#check twoV_tends
#print axioms twoV_tends
#check endL_holds
#print axioms endL_holds
#check endL_tends
#print axioms endL_tends
#check endL_bounds
#print axioms endL_bounds
#check endR_holds
#print axioms endR_holds
#check endR_tends
#print axioms endR_tends
#check endR_bounds
#print axioms endR_bounds
#check massL_holds
#print axioms massL_holds
#check massL_tends
#print axioms massL_tends
#check massL_bounds
#print axioms massL_bounds
#check massR_holds
#print axioms massR_holds
#check massR_tends
#print axioms massR_tends
#check massR_bounds
#print axioms massR_bounds

end HilbertPolya.Spectral.PrimeBands.Refinement
