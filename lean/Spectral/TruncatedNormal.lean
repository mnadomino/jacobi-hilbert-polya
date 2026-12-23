import Spectral.MidpointError

/-! Actual clipped normal primitive for the finite selection.
The common scalar of the normal density cancels in the ratio. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
namespace Normal

def shape (v x : ℝ) := Real.exp (-(x^2) / (2*v))
def clip (R x : ℝ) := max (-R) (min x R)
def mass (v R : ℝ) := ∫ x in -R..R, shape v x
def primitive (v R x : ℝ) :=
  (∫ t in -R..clip R x, shape v t) / mass v R

variable {v R : ℝ}

theorem continuous (v : ℝ) : Continuous (shape v) := by unfold shape; fun_prop

theorem retained (hv : 1 ≤ v) (hr : 1 ≤ R) : 1 ≤ mass v R := by
  have h : ∀ x ∈ Icc (-1 : ℝ) 1, (1:ℝ)/2 ≤ shape v x := by
    intro x hx
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hx2 : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    have hq : -(1:ℝ)/2 ≤ -(x^2) / (2*v) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  calc
    1 = ∫ _x in (-1:ℝ)..1, (1:ℝ)/2 := by norm_num [intervalIntegral.integral_const]
    _ ≤ ∫ x in (-1:ℝ)..1, shape v x :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((continuous v).intervalIntegrable _ _) h
    _ ≤ mass v R := intervalIntegral.integral_mono_interval (neg_le_neg hr) (by norm_num) hr
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      ((continuous v).intervalIntegrable _ _)

theorem diff (v R x y : ℝ) :
    primitive v R x - primitive v R y =
      (∫ t in clip R y..clip R x, shape v t) / mass v R := by
  rw [primitive,primitive,← sub_div]
  have eq := intervalIntegral.integral_add_adjacent_intervals
    ((continuous v).intervalIntegrable (-R) (clip R y) (μ := volume))
    ((continuous v).intervalIntegrable (clip R y) (clip R x))
  rw [← eq,add_sub_cancel_left]

theorem lipschitz (hv : 1 ≤ v) (hr : 1 ≤ R) (x y : ℝ) :
    |primitive v R x - primitive v R y| ≤ 1 * |x-y| := by
  rw [diff,abs_div,abs_of_pos (show 0 < mass v R by linarith [retained hv hr])]
  have hb : ∀ t ∈ uIoc (clip R y) (clip R x), ‖shape v t‖ ≤ (1 : ℝ) := by
    intro t _
    rw [shape,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
  have hc : |clip R x - clip R y| ≤ |x-y| := by
    unfold clip
    simp only [max_def,min_def]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]
  refine le_trans (div_le_self (abs_nonneg _) (retained hv hr)) ?_
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (mul_le_mul_of_nonneg_left hc zero_le_one)

def radius (q l : ℕ) := l * Real.log q / 3
def variance (q J l : ℕ) := bandVariance J * bandTime q J l
def law (q J l : ℕ) := primitive (variance q J l) (radius q l)

theorem is_cdf {q l : ℕ} (hv : 1 ≤ v) (hr : 1 ≤ radius q l) :
    CDF q l (primitive v (radius q l)) 1 := by
  have hd : 0 < mass v (radius q l) := by linarith [retained hv hr]
  refine ⟨?_,lipschitz hv hr,?_,?_⟩
  · intro x y h
    rw [← sub_nonneg,diff]
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall
      (max_le_max le_rfl (min_le_min h le_rfl)) (fun t => (Real.exp_pos _).le)) hd.le
  · intro x hx
    rw [neg_div] at hx
    have he : clip (radius q l) x = -radius q l :=
      max_eq_left ((min_le_left _ _).trans hx.le)
    simp [primitive,he]
  · intro x hx
    change radius q l < x at hx
    have he : clip (radius q l) x = radius q l := by
      rw [clip,min_eq_right hx.le,max_eq_right (by linarith)]
    rw [primitive,he]
    exact div_self hd.ne'

theorem eventual {q J : ℕ} (hq : q.Prime) :
    ∀ᶠ l in atTop, CDF q l (law q J l) 1 := by
  have hp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have ht : Tendsto (variance q J) atTop atTop :=
    (bandTime_atTop hq).const_mul_atTop (bandVariance_pos J)
  have hr : Tendsto (fun l : ℕ => (l : ℝ) * Real.log q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  filter_upwards [ht.eventually (eventually_ge_atTop 1),hr.eventually (eventually_ge_atTop 3)]
    with l hv he
  exact is_cdf hv (by unfold radius; linarith)

theorem selected_normal {q J : ℕ} (hq : q.Prime) (hJ : 100000 ≤ J)
    {b : Selection q J} (hb : ∀ᶠ l in atTop, Certified b (law q J) l) :
    Small q J (fun l u => selected b l u - finiteSum q J l (distributed q (law q J) l) u) :=
  choice_grid hq hJ zero_le_one (eventual hq) hb

theorem selected_approx {q J : ℕ} (hq : q.Prime) (hJ : 100000 ≤ J)
    {b : Selection q J} (hb : ∀ᶠ l in atTop, Certified b (law q J) l)
    (tail : Small q J (fun l u => finiteSum q J l (distributed q (law q J) l) u -
      smooth q J (bandTime q J l) u)) :
    ∀ᶠ l : ℕ in atTop,
      IntegrableOn (fun u => |selected b l u - smooth q J (bandTime q J l) u|) (bandDomain q J l) ∧
      (∫ u in bandDomain q J l, |selected b l u - smooth q J (bandTime q J l) u|) ≤
        1 / bandM q J l :=
  to_approx hq hJ zero_le_one (eventual hq) hb tail

#print axioms retained
#print axioms diff
#print axioms lipschitz
#print axioms is_cdf
#print axioms eventual
#print axioms selected_normal
#print axioms selected_approx
end Normal
end HilbertPolya.Spectral.PrimeBands
