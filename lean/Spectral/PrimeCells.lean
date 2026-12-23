import Spectral.PrimeBands

/-! Detection §6.1. The finite prime range and the translated trimmed cells
are independent of the choice rule. Indices start at zero as in `cell`. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Set
open scoped Classical

/-- The integer lower endpoint X / b². -/
def lower (q J l : ℕ) := ((q ^ l)^J)^2 * (q ^ l)^98

def primes (q J l : ℕ) : Finset ℕ :=
  (Finset.range (upper q J l + 1)).filter fun p => p.Prime ∧ lower q J l ≤ p

def trimmed (q J l : ℕ) (i : Fin (cellCount q J l)) (j : ℤ) : Set ℝ :=
  let a := Real.log q / cellCount q J l
  let offset := (j : ℝ) * Real.log q
  let ε := (bandM q J l ^ 7)⁻¹
  Icc (i.val * a + offset + ε) (((i.val : ℝ)+1) * a + offset - ε)

def h (q J l : ℕ) (i : Fin (cellCount q J l)) (j : ℤ) (u : ℝ) : ℝ :=
  ∑ p ∈ primes q J l,
    if Real.log p - bandTime q J l + u ∈ trimmed q J l i j then weight p else 0

variable {q J l p : ℕ} {i k : Fin (cellCount q J l)} {j r : ℤ} {x u : ℝ}

theorem cell_eq_trimmed (b : Selection q J) (l : ℕ) (i : Fin (cellCount q J l)) :
    cell b l i = trimmed q J l i (b.shift l i) := rfl

theorem mem_primes : p ∈ primes q J l ↔ p.Prime ∧ lower q J l ≤ p ∧ p ≤ upper q J l := by
  simp only [primes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  tauto

theorem lower_eq (hq : q.Prime) :
    (lower q J l : ℝ) = bandM q J l ^ 2 * ((q : ℝ)^l)^100 / ((q : ℝ)^l)^2 := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  apply (eq_div_iff (by positivity)).mpr
  unfold lower bandM
  push_cast
  rw [mul_assoc, ← pow_add]

theorem upper_eq (q J l : ℕ) :
    (upper q J l : ℝ) = bandM q J l ^ 2 * ((q : ℝ)^l)^100 * ((q : ℝ)^l)^2 := by
  unfold upper bandM
  push_cast
  rw [mul_assoc, ← pow_add]

theorem bandDomain_eq (hq : q.Prime) :
    bandDomain q J l = Icc (-(l * Real.log q)) (l * Real.log q) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have he : deficitKappa J * bandTime q J l = l * Real.log q := by
    unfold deficitKappa bandTime bandM
    rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    field_simp
  rw [bandDomain, he]

theorem prime_bounds (hq : q.Prime) (hp : 0 < p) (hu : u ∈ bandDomain q J l)
    (hz : Real.log p - bandTime q J l + u ∈ bandDomain q J l) :
    lower q J l ≤ p ∧ p ≤ upper q J l := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [bandDomain_eq hq] at hu hz
  have hn : 0 < q := hq.pos
  have hs (n : ℕ) : Real.log (↑(((q ^ l)^J)^2 * (q ^ l)^n : ℕ) : ℝ) =
      bandTime q J l + ((n : ℝ) - 100) * (l * Real.log q) := by
    unfold bandTime bandM
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  constructor
  · have hL : 0 < (lower q J l : ℝ) := by unfold lower; positivity
    suffices (lower q J l : ℝ) ≤ p by exact_mod_cast this
    apply (Real.log_le_log_iff hL hp').mp
    rw [lower, hs]
    norm_num
    linarith [hz.1, hu.2]
  · have hU : 0 < (upper q J l : ℝ) := by unfold upper; positivity
    suffices (p : ℝ) ≤ upper q J l by exact_mod_cast this
    apply (Real.log_le_log_iff hp' hU).mp
    rw [upper, hs]
    norm_num
    linarith [hz.2, hu.1]

private theorem grid_unique {a : ℝ} (ha : 0 ≤ a)
    (hj : (j : ℝ) * a < x ∧ x < ((j : ℝ) + 1) * a)
    (hr : (r : ℝ) * a < x ∧ x < ((r : ℝ) + 1) * a) : j = r := by
  rcases lt_trichotomy j r with hlt | he | hgt
  · have hle : (j : ℝ) + 1 ≤ r := by exact_mod_cast Int.add_one_le_of_lt hlt
    exact ((hj.2.trans_le (mul_le_mul_of_nonneg_right hle ha)).not_ge hr.1.le).elim
  · exact he
  · have hle : (r : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt hgt
    exact ((hr.2.trans_le (mul_le_mul_of_nonneg_right hle ha)).not_ge hj.1.le).elim

theorem trimmed_inner (hq : q.Prime) (hx : x ∈ trimmed q J l i j) :
    let a := Real.log q / cellCount q J l
    i.val * a < x - j * Real.log q ∧ x - j * Real.log q < ((i.val : ℝ) + 1) * a := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have he : 0 < (bandM q J l ^ 7)⁻¹ := by unfold bandM; positivity
  change _ ∈ Icc _ _ at hx
  dsimp only
  constructor <;> linarith [hx.1, hx.2]

theorem trimmed_period (hq : q.Prime) (hx : x ∈ trimmed q J l i j) :
    (j : ℝ) * Real.log q < x ∧ x < ((j : ℝ) + 1) * Real.log q := by
  have hn : 0 < (cellCount q J l : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hP : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hi : (i.val : ℝ) + 1 ≤ cellCount q J l := by exact_mod_cast i.isLt
  have ha := div_nonneg hP.le hn.le
  obtain ⟨h₁,h₂⟩ := trimmed_inner hq hx
  have hi' := mul_le_mul_of_nonneg_right hi ha
  rw [mul_div_cancel₀ _ hn.ne'] at hi'
  constructor
  · exact sub_pos.mp (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) ha) h₁)
  · linarith

/-- Distinct translated cells are disjoint even for arbitrary integer shifts. -/
theorem trimmed_disjoint (hq : q.Prime) (hne : (i,j) ≠ (k,r)) :
    Disjoint (trimmed q J l i j) (trimmed q J l k r) := by
  refine Set.disjoint_left.mpr fun x hi hk => ?_
  have hP : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  have hj := grid_unique hP (trimmed_period hq hi) (trimmed_period hq hk)
  subst r
  have he : (i.val : ℤ) = k.val := by
    apply grid_unique (x := x - j * Real.log q)
      (div_nonneg hP (Nat.cast_nonneg (cellCount q J l)))
    · simpa only [Int.cast_natCast] using trimmed_inner hq hi
    · simpa only [Int.cast_natCast] using trimmed_inner hq hk
  have hik : i = k := Fin.ext (by exact_mod_cast he)
  exact hne (by rw [hik])

theorem trimmed_subset_band (hq : q.Prime) (hj : -(l : ℤ) ≤ j ∧ j < l) :
    trimmed q J l i j ⊆ bandDomain q J l := by
  rw [bandDomain_eq hq]
  intro x hx
  have hP : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  have h₁ : -(l : ℝ) ≤ j := by exact_mod_cast hj.1
  have h₂ : (j : ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_of_lt hj.2
  obtain ⟨ha,hb⟩ := trimmed_period hq hx
  rw [← neg_mul]
  exact ⟨(mul_le_mul_of_nonneg_right h₁ hP).trans ha.le,
    hb.le.trans (mul_le_mul_of_nonneg_right h₂ hP)⟩

theorem prime_support (hq : q.Prime) (hj : -(l : ℤ) ≤ j ∧ j < l)
    (hu : u ∈ bandDomain q J l) (hp : p.Prime)
    (hz : Real.log p - bandTime q J l + u ∈ trimmed q J l i j) :
    p ∈ primes q J l :=
  mem_primes.mpr ⟨hp, prime_bounds hq hp.pos hu (trimmed_subset_band hq hj hz)⟩

/-- For a fixed argument the selected cells contribute either one copy of the
weight or none. This step needs no bounds on the selected translations. -/
theorem sum_cell (b : Selection q J) (hq : q.Prime) (l : ℕ) (x w : ℝ) :
    (∑ i, if x ∈ trimmed q J l i (b.shift l i) then w else 0) =
      if ∃ i, x ∈ cell b l i then w else 0 := by
  split
  next hs =>
    obtain ⟨i,hi⟩ := hs
    rw [cell_eq_trimmed] at hi
    rw [Finset.sum_eq_single i, ite_eq_left hi]
    · intro k _ hk
      have hne : (k,b.shift l k) ≠ (i,b.shift l i) := fun he => hk (congrArg Prod.fst he)
      exact ite_eq_right fun hx => Set.disjoint_left.mp (trimmed_disjoint hq hne) hx hi
    · simp
  next hs =>
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun hi => hs ⟨i,hi⟩

/-- Exact decomposition on the full closed band, for any admissible selection. -/
theorem selected_eq_sum_h (b : Selection q J) (hq : q.Prime) (hl : 0 < l)
    (hu : u ∈ bandDomain q J l) :
    selected b l u = ∑ i, h q J l i (b.shift l i) u := by
  unfold h
  rw [Finset.sum_comm]
  simp only [sum_cell b hq]
  rw [selected, primes, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases hs : ∃ i, Real.log p - bandTime q J l + u ∈ cell b l i
    · obtain ⟨i,hi⟩ := hs
      have hlo := (mem_primes.mp (prime_support hq (b.bounds l hl i) hu hp
        (i := i) hi)).2.1
      rw [ite_eq_left ⟨hp,i,hi⟩, ite_eq_left ⟨hp,hlo⟩, ite_eq_left ⟨i,hi⟩]
    · simp [hs]
  · simp [hp]

#check trimmed_disjoint
#check prime_support
#check selected_eq_sum_h
#print axioms lower_eq
#print axioms upper_eq
#print axioms trimmed_disjoint
#print axioms prime_support
#print axioms selected_eq_sum_h
end HilbertPolya.Spectral.PrimeBands
