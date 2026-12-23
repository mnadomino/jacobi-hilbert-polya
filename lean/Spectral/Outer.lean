import Spectral.GridData

/-! Detection §6.2. The logarithmic endpoints, the closed outer intervals
and the actual selected inner band. No restrictions on the selection
beyond its shift bounds, and no probabilistic inputs. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Set

variable {q J l : ℕ} (b : Selection q J)

def outerLeft (l : ℕ) (i : Fin (cellCount q J l)) : ℝ :=
  i.val * mesh q J l + b.shift l i * Real.log q

def outerRight (l : ℕ) (i : Fin (cellCount q J l)) : ℝ :=
  (i.val + 1 : ℝ) * mesh q J l + b.shift l i * Real.log q

def outerCell (l : ℕ) (i : Fin (cellCount q J l)) : Set ℝ :=
  Icc (Real.exp (outerLeft b l i)) (Real.exp (outerRight b l i))

def outerBand (l : ℕ) : Set ℝ := ⋃ i, outerCell b l i

def innerBand (l : ℕ) : Set ℝ := ⋃ i, Real.exp '' cell b l i

theorem cell_endpoints (l : ℕ) (i : Fin (cellCount q J l)) :
    cell b l i = Icc (outerLeft b l i + trim q J l) (outerRight b l i - trim q J l) := rfl

theorem outer_width (l : ℕ) (i : Fin (cellCount q J l)) :
    outerRight b l i - outerLeft b l i = mesh q J l := by
  unfold outerLeft outerRight
  ring

theorem mesh_total (hq : q.Prime) :
    (cellCount q J l : ℝ) * mesh q J l = Real.log q := by
  have hp := hq.pos
  exact mul_div_cancel₀ _ (by unfold cellCount; positivity)

theorem outer_mesh_pos (hq : q.Prime) : 0 < mesh q J l := by
  have hp := hq.pos
  exact div_pos (Real.log_pos (by exact_mod_cast hq.one_lt)) (by unfold cellCount; positivity)

theorem outer_period (hq : q.Prime) (i : Fin (cellCount q J l)) :
    b.shift l i * Real.log q ≤ outerLeft b l i ∧
    outerRight b l i ≤ (b.shift l i + 1 : ℝ) * Real.log q := by
  have ha := (outer_mesh_pos (J := J) (l := l) hq).le
  have hi : (i.val : ℝ) + 1 ≤ cellCount q J l := by exact_mod_cast i.isLt
  have ht := mul_le_mul_of_nonneg_right hi ha
  rw [mesh_total hq] at ht
  unfold outerLeft outerRight
  exact ⟨le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ha), by linarith⟩

theorem outer_bounds (hq : q.Prime) (hl : 0 < l) (i : Fin (cellCount q J l)) :
    ((q : ℝ)^l)⁻¹ ≤ Real.exp (outerLeft b l i) ∧
    Real.exp (outerRight b l i) ≤ (q : ℝ)^l := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hP := (Real.log_pos (show 1 < (q : ℝ) by exact_mod_cast hq.one_lt)).le
  obtain ⟨h₁,h₂⟩ := b.bounds l hl i
  have hs : -(l : ℝ) ≤ b.shift l i := by exact_mod_cast h₁
  have ht : (b.shift l i : ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_of_lt h₂
  have he : Real.exp ((l : ℝ) * Real.log q) = (q : ℝ)^l := by
    rw [Real.exp_nat_mul, Real.exp_log hp]
  rw [← he, ← Real.exp_neg, Real.exp_le_exp, Real.exp_le_exp, ← neg_mul]
  exact ⟨(mul_le_mul_of_nonneg_right hs hP).trans (outer_period b hq i).1,
    (outer_period b hq i).2.trans (mul_le_mul_of_nonneg_right ht hP)⟩

theorem outer_location (hq : q.Prime) (hl : 0 < l) :
    outerBand b l ⊆ Icc ((q : ℝ)^l)⁻¹ ((q : ℝ)^l) :=
  iUnion_subset fun i => Icc_subset_Icc (outer_bounds b hq hl i).1 (outer_bounds b hq hl i).2

theorem outer_separated (hq : q.Prime) {i k : Fin (cellCount q J l)} (hne : i ≠ k) :
    outerRight b l i ≤ outerLeft b l k ∨ outerRight b l k ≤ outerLeft b l i := by
  have hp := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast hq.one_lt.le)
  have diff (s t : Fin (cellCount q J l)) (h : b.shift l s < b.shift l t) :
      outerRight b l s ≤ outerLeft b l t := by
    have hh : (b.shift l s : ℝ) + 1 ≤ b.shift l t := by exact_mod_cast Int.add_one_le_of_lt h
    exact (outer_period b hq s).2.trans
      ((mul_le_mul_of_nonneg_right hh hp).trans (outer_period b hq t).1)
  have same (s t : Fin (cellCount q J l)) (h : b.shift l s = b.shift l t) (hst : s < t) :
      outerRight b l s ≤ outerLeft b l t := by
    have hh : (s.val : ℝ) + 1 ≤ t.val := by exact_mod_cast (show s.val + 1 ≤ t.val from hst)
    unfold outerRight outerLeft
    rw [h]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hh (outer_mesh_pos hq).le) _
  rcases lt_trichotomy (b.shift l i) (b.shift l k) with h | h | h
  · exact Or.inl (diff i k h)
  · exact (lt_or_gt_of_ne hne).imp (same i k h) (same k i h.symm)
  · exact Or.inr (diff k i h)

theorem outer_disjoint (hq : q.Prime) {i k : Fin (cellCount q J l)} (hne : i ≠ k) :
    Disjoint (interior (outerCell b l i)) (interior (outerCell b l k)) := by
  rw [outerCell, outerCell, interior_Icc, interior_Icc]
  refine Set.disjoint_left.mpr fun x hi hk => ?_
  rcases outer_separated b hq hne with h | h
  · exact (hi.2.trans_le (Real.exp_le_exp.mpr h)).not_ge hk.1.le
  · exact (hk.2.trans_le (Real.exp_le_exp.mpr h)).not_ge hi.1.le

/-- Every residue, including zero, has a selected lift. -/
theorem outer_log_orbit (l : ℕ) (hq : q.Prime) (x : ℝ) :
    ∃ n : ℤ, x + n * Real.log q ∈ ⋃ i, Icc (outerLeft b l i) (outerRight b l i) := by
  have hp := Real.log_pos (show 1 < (q : ℝ) by exact_mod_cast hq.one_lt)
  obtain ⟨r,hr⟩ := (existsUnique_sub_zsmul_mem_Ico hp x 0).exists
  rw [zsmul_eq_mul, zero_add] at hr
  let y := x - r * Real.log q
  have ha := outer_mesh_pos (J := J) (l := l) hq
  have hy : 0 ≤ y / mesh q J l := div_nonneg hr.1 ha.le
  have hn : ⌊y / mesh q J l⌋₊ < cellCount q J l := by
    rw [Nat.floor_lt hy, div_lt_iff₀ ha, mesh_total hq]
    exact hr.2
  let i : Fin (cellCount q J l) := ⟨_,hn⟩
  have hlo : i.val * mesh q J l ≤ y := (le_div_iff₀ ha).mp (Nat.floor_le hy)
  have hhi : y < (i.val + 1 : ℝ) * mesh q J l :=
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  refine ⟨b.shift l i - r, mem_iUnion.mpr ⟨i, ?_⟩⟩
  unfold outerLeft outerRight
  rw [Int.cast_sub, mem_Icc]
  unfold y at hlo hhi
  constructor <;> linarith

theorem outer_orbit (l : ℕ) (hq : q.Prime) {x : ℝ} (hx : 0 < x) :
    ∃ n : ℤ, x * (q : ℝ) ^ n ∈ outerBand b l := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  obtain ⟨n,hn⟩ := outer_log_orbit b l hq (Real.log x)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hn
  refine ⟨n, mem_iUnion.mpr ⟨i, ?_⟩⟩
  rw [outerCell, ← Real.image_exp_Icc]
  refine ⟨Real.log (x * (q : ℝ)^n), ?_, Real.exp_log (by positivity)⟩
  rwa [Real.log_mul hx.ne' (by positivity), Real.log_zpow]

#check outer_orbit
#check outer_location
#check outer_disjoint
#print axioms cell_endpoints
#print axioms outer_width
#print axioms mesh_total
#print axioms outer_mesh_pos
#print axioms outer_period
#print axioms outer_bounds
#print axioms outer_location
#print axioms outer_separated
#print axioms outer_disjoint
#print axioms outer_log_orbit
#print axioms outer_orbit
end HilbertPolya.Spectral.PrimeBands
