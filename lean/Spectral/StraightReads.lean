import Spectral.ReadPlan

/-! Actual profiles in arithmetic §§3–4 on a retained plan. All
inequalities are pointwise, before installing the observations. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real

def firstTent (a c x : ℝ) := x/2 - (4/a)*|x-c|
def lastTent (T p x : ℝ) := min (x/64 - T/(256*p)) (65*T/64 - T/(256*p) - x)

theorem first_ends {a c : ℝ} (ha : 0 < a) (hu : a ≤ 1/4) (hc : 0 < c) :
    firstTent a c (c*exp (-a)) < 0 ∧ firstTent a c (c*exp a) < 0 ∧
    firstTent a c c = c/2 := by
  have aux {x : ℝ} (he : x*a < 8*|x-c|) : firstTent a c x < 0 := by
    unfold firstTent
    rw [sub_neg, div_mul_eq_mul_div, lt_div_iff₀ ha]
    linarith
  refine ⟨aux ?_,aux ?_,by simp [firstTent]⟩
  · have h : c*exp (-a)*(a+1) ≤ c := by
      apply le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp a) (by positivity))
      rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
    linarith [neg_le_abs (c*exp (-a)-c),show 0 < c*exp (-a)*a by positivity]
  · have h : c * (a+1) ≤ c * exp a := mul_le_mul_of_nonneg_left (add_one_le_exp _) hc.le
    have h' := mul_le_mul_of_nonneg_left (exp_bound_div_one_sub_of_interval ha.le
      (show a < 1 by linarith)) hc.le
    have le : c*exp a ≤ 2*c := by
      have ht : 1/(1-a) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith [mul_le_mul_of_nonneg_left ht hc.le]
    linarith [le_abs_self (c*exp a-c),mul_le_mul_of_nonneg_right le ha.le,
      show 0 < c*a by positivity]

theorem first_clear {a x c : ℝ} (ha : 0 < a) (hu : a ≤ 1/4)
    (hx : 0 < x) (hc : 0 < c) (near : |log x - log c| ≤ a/256) :
    (15/32)*x ≤ firstTent a c x := by
  have h : |1-c/x| ≤ a/128 := by
    have hz : c/x = exp (log c - log x) := by rw [exp_sub,exp_log hc,exp_log hx]
    have ht := abs_le.mp near
    have h₁ : exp (a/256) ≤ 1 + a/128 := by
      apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [hz,abs_le]
    constructor
    · linarith [(exp_le_exp.mpr (show log c - log x ≤ a/256 by linarith)).trans h₁]
    · linarith [add_one_le_exp (log c - log x)]
  rw [← div_self hx.ne',← sub_div,abs_div,abs_of_pos hx,div_le_iff₀ hx] at h
  unfold firstTent
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_mul_eq_mul_div,div_le_iff₀ ha]
  linarith

theorem ReadPlan.clearance (r : ReadPlan) {X v : ℝ} (hx : 0 < X) (hv : v ∈ r.I) :
    ∃ i : r.ι, ∀ y : ℝ, 0 < y → |log y - log (exp v / X)| ≤ r.rad i / 512 →
      (15/32)*y ≤ firstTent (r.rad i) (exp (r.z i) / X) y := by
  obtain ⟨i,hi⟩ := r.cover v hv
  refine ⟨i,fun y hy h => first_clear (r.size i).1 (r.size i).2 hy (by positivity) ?_⟩
  rw [log_div (by positivity) hx.ne',log_exp] at h ⊢
  rw [abs_le] at hi h ⊢
  constructor <;> linarith

theorem last_profile {T p : ℝ} (ht : 0 < T) (hp : 1 ≤ p) :
    lastTent T p (T/(8*p)) < 0 ∧ lastTent T p (2*T) < 0 ∧
    lastTent T p T = T/64 - T/(256*p) ∧
    ∀ x ∈ Icc (T/p) T, (3/256)*x ≤ lastTent T p x := by
  have hp' : 0 < p := by linarith
  have he : 0 < T/(256*p) := by positivity
  have e : T/(256*p) = T/p/256 := by ring
  unfold lastTent
  refine ⟨lt_of_le_of_lt (min_le_left ..) ?_,lt_of_le_of_lt (min_le_right ..) ?_,
    min_eq_left (by linarith),fun x hx => le_min ?_ ?_⟩
  · rw [show T/(8*p) = T/p/8 by ring]
    linarith
  · linarith
  · linarith [hx.1]
  · linarith [hx.1,hx.2]

#print axioms first_ends
#print axioms first_clear
#print axioms ReadPlan.clearance
#print axioms last_profile
end HilbertPolya.Spectral.PrimeBands
