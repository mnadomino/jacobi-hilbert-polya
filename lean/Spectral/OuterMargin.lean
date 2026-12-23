import Spectral.Outer

/-! Detection §6.2. Explicit bounds valid already for J ≥ 2 and l ≥ 1. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Set

variable {q J l : ℕ}

theorem outer_scale (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l) :
    2 * (q : ℝ) ≤ bandM q J l ∧ (q : ℝ)^l ≤ bandM q J l := by
  have h₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have h₁ : 1 ≤ (q : ℝ) := by linarith
  have hb := le_self_pow₀ h₁ hl.ne'
  have hm : (q : ℝ)^l ≤ bandM q J l := le_self_pow₀ (h₁.trans hb) (by omega)
  refine ⟨?_,hm⟩
  calc
    _ ≤ (q : ℝ)^l * (q : ℝ)^l := mul_le_mul (h₂.trans hb) hb (Nat.cast_nonneg _) (by positivity)
    _ = ((q : ℝ)^l)^2 := (sq _).symm
    _ ≤ _ := pow_le_pow_right₀ (h₁.trans hb) hJ

theorem outer_count_eq (q J l : ℕ) :
    (cellCount q J l : ℝ) = (q : ℝ) * bandM q J l ^ 3 := by
  unfold cellCount bandM
  push_cast
  rfl

theorem outer_count (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l) :
    (cellCount q J l : ℝ) ≤ bandM q J l ^ 100 := by
  have hp : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have h := (outer_scale hq hJ hl).1
  have hm : (q : ℝ) ≤ bandM q J l := by linarith
  rw [outer_count_eq]
  calc
    _ ≤ bandM q J l * bandM q J l ^ 3 :=
      mul_le_mul_of_nonneg_right hm (pow_nonneg ((Nat.cast_nonneg _).trans hm) _)
    _ = bandM q J l ^ 4 := by ring
    _ ≤ _ := pow_le_pow_right₀ (hp.le.trans hm) (by decide)

theorem outer_trim_eq (hq : q.Prime) :
    2 * (cellCount q J l : ℝ) * trim q J l = 2 * q * (bandM q J l ^ 4)⁻¹ := by
  have hp := hq.pos
  have hm : 0 < bandM q J l := by unfold bandM; positivity
  rw [outer_count_eq, trim]
  field_simp

theorem outer_trim_le (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l) :
    2 * (cellCount q J l : ℝ) * trim q J l ≤ (bandM q J l ^ 3)⁻¹ := by
  have hp := hq.pos
  have hm : 0 < bandM q J l := by unfold bandM; positivity
  rw [outer_trim_eq hq]
  field_simp
  exact (outer_scale hq hJ hl).1

theorem outer_radius (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l) :
    (bandM q J l ^ 100)⁻¹ < trim q J l / (q : ℝ)^l := by
  obtain ⟨h,hb⟩ := outer_scale hq hJ hl
  have hp : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hm : 1 < bandM q J l := by linarith
  have hm' : 0 < bandM q J l := by linarith
  rw [trim, div_eq_mul_inv, ← mul_inv, inv_lt_inv₀ (by positivity) (by positivity)]
  calc
    _ ≤ bandM q J l ^ 7 * bandM q J l :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = bandM q J l ^ 8 := by ring
    _ < _ := pow_lt_pow_right₀ hm (by decide)

/-- The tangent inequality at the lower endpoint of each gap. -/
private theorem exp_gap {a x ε B : ℝ} (he : 0 ≤ ε) (hb : B⁻¹ ≤ Real.exp a)
    (hx : a + ε ≤ x) : ε / B ≤ Real.exp x - Real.exp a := by
  rw [div_eq_mul_inv, le_sub_iff_add_le]
  calc
    _ ≤ ε * Real.exp a + Real.exp a := by gcongr
    _ = Real.exp a * (ε + 1) := by ring
    _ ≤ Real.exp a * Real.exp ε :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp ε) (Real.exp_pos _).le
    _ = Real.exp (a + ε) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hx

variable (b : Selection q J)

theorem inner_gaps (hq : q.Prime) (hl : 0 < l) {i : Fin (cellCount q J l)}
    {x : ℝ} (hx : x ∈ Real.exp '' cell b l i) :
    trim q J l / (q : ℝ)^l ≤ x - Real.exp (outerLeft b l i) ∧
    trim q J l / (q : ℝ)^l ≤ Real.exp (outerRight b l i) - x := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [cell_endpoints, mem_Icc] at hu
  have hp := hq.pos
  have he : 0 ≤ trim q J l := by unfold trim bandM; positivity
  have hb := (outer_bounds b hq hl i).1
  exact ⟨exp_gap he hb hu.1, exp_gap he (hb.trans (Real.exp_le_exp.mpr
    ((le_add_of_nonneg_right he).trans hu.1))) (le_sub_iff_add_le.mp hu.2)⟩

theorem inner_margin (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l)
    {x : ℝ} (hx : x ∈ innerBand b l) :
    Metric.closedBall x (bandM q J l ^ 100)⁻¹ ⊆ interior (outerBand b l) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨ha,hc⟩ := inner_gaps b hq hl hi
  have hr := outer_radius hq hJ hl
  refine Subset.trans ?_ (interior_mono (subset_iUnion (outerCell b l) i))
  rw [Real.closedBall_eq_Icc, outerCell, interior_Icc]
  intro y hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

#check outer_count
#check outer_trim_le
#check inner_gaps
#check inner_margin
#print axioms outer_scale
#print axioms outer_count_eq
#print axioms outer_count
#print axioms outer_trim_eq
#print axioms outer_trim_le
#print axioms outer_radius
#print axioms inner_gaps
#print axioms inner_margin
end HilbertPolya.Spectral.PrimeBands
