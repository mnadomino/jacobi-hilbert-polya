import Spectral.BoxData

/-! Soundness and endpoint convergence of rational interval operations. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.GreedyCost.Box
open Filter Topology

variable {x y : ℝ}

section
variable {a b : Box}

theorem Holds.plus (ha : a.Holds x) (hb : b.Holds y) : (a.plus b).Holds (x + y) := by
  simp only [Holds, Box.plus, Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem Holds.neg (ha : a.Holds x) : (a.neg).Holds (-x) := by
  simp only [Holds, Box.neg, Rat.cast_neg]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

theorem Holds.minus (ha : a.Holds x) (hb : b.Holds y) : (a.minus b).Holds (x - y) := by
  simp only [Holds, Box.minus, Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

theorem Holds.lower (ha : a.Holds x) (hb : b.Holds y) : (a.lower b).Holds (min x y) := by
  simp only [Holds, Box.lower, Rat.cast_min]
  exact ⟨min_le_min ha.1 hb.1, min_le_min ha.2 hb.2⟩

theorem Holds.upper (ha : a.Holds x) (hb : b.Holds y) : (a.upper b).Holds (max x y) := by
  simp only [Holds, Box.upper, Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩

private theorem scale_bounds (t : ℝ) (hb : b.Holds y) :
    min (t * b.lo) (t * b.hi) ≤ t * y ∧ t * y ≤ max (t * b.lo) (t * b.hi) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hb.1 ht),
      (mul_le_mul_of_nonneg_left hb.2 ht).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb.2 ht),
      (mul_le_mul_of_nonpos_left hb.1 ht).trans (le_max_left _ _)⟩

theorem Holds.times (ha : a.Holds x) (hb : b.Holds y) : (a.times b).Holds (x * y) := by
  simp only [Holds, Box.times, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have hl := scale_bounds a.lo hb
  have hu := scale_bounds a.hi hb
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (hl.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hu.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hu.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (hl.2.trans (le_max_left _ _))⟩

theorem Holds.divide (ha : a.Holds x) (hb : b.Holds y) (hbpos : 0 < b.lo ∨ b.hi < 0) :
    (a.divide b).Holds (x / y) := by
  rw [Box.divide, div_eq_mul_inv]
  apply ha.times
  simp only [Holds, Box.recip, Rat.cast_inv]
  rcases hbpos with h | h
  · have hl : (0 : ℝ) < b.lo := by exact_mod_cast h
    exact ⟨inv_anti₀ (hl.trans_le hb.1) hb.2, inv_anti₀ hl hb.1⟩
  · have hu : (b.hi : ℝ) < 0 := by exact_mod_cast h
    have hy := hb.2.trans_lt hu
    exact ⟨(inv_le_inv_of_neg hu hy).mpr hb.2,
      (inv_le_inv_of_neg hy (hb.1.trans_lt hy)).mpr hb.1⟩

theorem holds_total {ι : Type} (s : Finset ι) {f : ι → Box} {x : ι → ℝ}
    (h : ∀ i ∈ s, (f i).Holds (x i)) : (total s f).Holds (∑ i ∈ s, x i) := by
  simp only [Holds, Box.total, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i hi => (h i hi).1, Finset.sum_le_sum fun i hi => (h i hi).2⟩

end

section
variable {a b : ℕ → Box}

theorem Tends.plus (ha : Tends a x) (hb : Tends b y) :
    Tends (fun d => (a d).plus (b d)) (x + y) := by
  simp only [Tends, Box.plus, Rat.cast_add]
  exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem Tends.neg (ha : Tends a x) :
    Tends (fun d => (a d).neg) (-x) := by
  simp only [Tends, Box.neg, Rat.cast_neg]
  exact ⟨ha.2.neg, ha.1.neg⟩

theorem Tends.minus (ha : Tends a x) (hb : Tends b y) :
    Tends (fun d => (a d).minus (b d)) (x - y) := by
  simp only [Tends, Box.minus, Rat.cast_sub]
  exact ⟨ha.1.sub hb.2, ha.2.sub hb.1⟩

theorem Tends.lower (ha : Tends a x) (hb : Tends b y) :
    Tends (fun d => (a d).lower (b d)) (min x y) := by
  simp only [Tends, Box.lower, Rat.cast_min]
  exact ⟨ha.1.min hb.1, ha.2.min hb.2⟩

theorem Tends.upper (ha : Tends a x) (hb : Tends b y) :
    Tends (fun d => (a d).upper (b d)) (max x y) := by
  simp only [Tends, Box.upper, Rat.cast_max]
  exact ⟨ha.1.max hb.1, ha.2.max hb.2⟩

theorem Tends.times (ha : Tends a x) (hb : Tends b y) :
    Tends (fun d => (a d).times (b d)) (x * y) := by
  simp only [Tends, Box.times, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have ll := ha.1.mul hb.1
  have lu := ha.1.mul hb.2
  have ul := ha.2.mul hb.1
  have uu := ha.2.mul hb.2
  constructor
  · simpa only [min_self] using (ll.min lu).min (ul.min uu)
  · simpa only [max_self] using (ll.max lu).max (ul.max uu)

theorem Tends.divide (ha : Tends a x) (hb : Tends b y) (hy : y ≠ 0) :
    Tends (fun d => (a d).divide (b d)) (x / y) := by
  have hr : Tends (fun d => (b d).recip) y⁻¹ := by
    simp only [Tends, Box.recip, Rat.cast_inv]
    exact ⟨hb.2.inv₀ hy, hb.1.inv₀ hy⟩
  rw [div_eq_mul_inv]
  exact ha.times hr

theorem tends_total {ι : Type} (s : Finset ι) {f : ℕ → ι → Box} {x : ι → ℝ}
    (h : ∀ i ∈ s, Tends (fun d => f d i) (x i)) :
    Tends (fun d => total s (f d)) (∑ i ∈ s, x i) := by
  simp only [Tends, Box.total, Rat.cast_sum]
  exact ⟨tendsto_finsetSum (f := fun i d => ((f d i).lo : ℝ)) s fun i hi => (h i hi).1,
    tendsto_finsetSum (f := fun i d => ((f d i).hi : ℝ)) s fun i hi => (h i hi).2⟩

end

#check Holds.plus
#print axioms Holds.plus
#check Holds.neg
#print axioms Holds.neg
#check Holds.minus
#print axioms Holds.minus
#check Holds.lower
#print axioms Holds.lower
#check Holds.upper
#print axioms Holds.upper
#check Holds.times
#print axioms Holds.times
#check Holds.divide
#print axioms Holds.divide
#check holds_total
#print axioms holds_total
#check Tends.plus
#print axioms Tends.plus
#check Tends.neg
#print axioms Tends.neg
#check Tends.minus
#print axioms Tends.minus
#check Tends.lower
#print axioms Tends.lower
#check Tends.upper
#print axioms Tends.upper
#check Tends.times
#print axioms Tends.times
#check Tends.divide
#print axioms Tends.divide
#check tends_total
#print axioms tends_total
end HilbertPolya.Spectral.GreedyCost.Box
