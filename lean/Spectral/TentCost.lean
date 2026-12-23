import Spectral.PrimeCells

/-! Supplement S §4. The two head charges per lane, with the crossing
in the denominator. All parameters precede the display limit. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

namespace Pressure
open Real

def speed (b z : ℝ) := exp z / b
def gap (m H b z : ℝ) := 6 * log m - H - speed b z
def charge (m H b X z : ℝ) := 2 * exp (-gap m H b z) / (exp z / X)

variable {b m X H z T U p : ℝ}

theorem first_budget {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    x + exp (-(2*x)) < 1 := by
  rw [Real.exp_neg, ← lt_sub_iff_add_lt', inv_lt_iff_one_lt_mul₀ (by positivity)]
  have h := Real.add_one_lt_exp (show 2*x ≠ 0 by positivity)
  nlinarith [mul_lt_mul_of_pos_right h (show 0 < 1-x by linarith)]

theorem unit_cost (hb : 0 < b) (hm : 0 < m) (hX : 0 < X)
    (hz : exp z ∈ Icc b⁻¹ b) :
    b/(2*X) * charge m H b X z ≤ exp (1+H) * b^2 / m^6 := by
  have hs : speed b z ≤ 1 := (div_le_one hb).mpr hz.2
  have he : exp (-gap m H b z) ≤ exp (1+H) / m^6 := by
    have hlog : exp (6 * log m) = m^6 := by
      simpa using (Real.exp_nat_mul (log m) 6).trans (congrArg (· ^ 6) (Real.exp_log hm))
    rw [← hlog, ← Real.exp_sub, Real.exp_le_exp, gap]
    linarith
  have hrec : 1 / exp z ≤ b := by rw [one_div]; exact (inv_le_comm₀ (by positivity) hb).mpr hz.1
  calc
    _ = exp (-gap m H b z) * b * (1 / exp z) := by unfold charge; field_simp
    _ ≤ (exp (1+H) / m^6) * b * b := by gcongr
    _ = _ := by ring

theorem first_cost {ι : Type} [Fintype ι] (centers : ι → ℝ) {R k : ℝ}
    (hb : 0 < b) (hm : 0 < m) (hX : 0 < X)
    (hz : ∀ i, exp (centers i) ∈ Icc b⁻¹ b)
    (hc : (Fintype.card ι : ℝ) ≤ R * k) :
    b/(2*X) * (U + ∑ i, charge m H b X (centers i)) ≤
      b/(2*X)*U + (R * exp (1+H)) * k * b^2 / m^6 := by
  rw [mul_add, Finset.mul_sum]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ _i : ι, exp (1+H) * b^2 / m^6 :=
      Finset.sum_le_sum fun i _ => unit_cost hb hm hX (hz i)
    _ = (Fintype.card ι : ℝ) * (exp (1+H) * b^2 / m^6) := by simp
    _ ≤ (R*k) * (exp (1+H) * b^2 / m^6) := by gcongr
    _ = _ := by ring

def lastTime (T p : ℝ) := (T/64 - T/(256*p)) / (27/320)

theorem last_budget : exp (-(1/64)) + exp (-log 65) < 1 := by
  rw [exp_neg,exp_neg, exp_log (by norm_num)]
  have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1/64+1)
    (add_one_lt_exp (by norm_num))
  rw [one_div, one_div] at h
  linarith

theorem log65 : log 65 < 21/5 := by
  have h : (163 : ℝ)/60 ≤ exp 1 := by
    have e := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at e
    exact e
  rw [Real.log_lt_iff_lt_exp (by norm_num),show (21:ℝ)/5 = (4:ℕ)*(1:ℝ) + 1/5 by norm_num,
    Real.exp_add, Real.exp_nat_mul]
  have h' := Real.add_one_lt_exp (by norm_num : (1:ℝ)/5 ≠ 0)
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) h 4) h'.le (by norm_num) (by positivity))

theorem last_cost (ht : 0 < T) (hp : 1 ≤ p) (hu : 0 ≤ U) (hsmall : T*U ≤ 1/20) :
    0 < lastTime T p ∧ 0 ≤ U + log 65 / T ∧
    lastTime T p * (U + log 65 / T) < 85/108 := by
  have hp' : 0 < p := by linarith
  have hn : 0 ≤ U + log 65 / T :=
    add_nonneg hu (div_nonneg (log_nonneg (by norm_num)) ht.le)
  have ht' : T/(256*p) ≤ T/256 := by gcongr; linarith
  have hlt : lastTime T p ≤ (5/27)*T := by
    unfold lastTime
    linarith [show 0 < T/(256*p) by positivity]
  refine ⟨by unfold lastTime; linarith,hn,?_⟩
  calc
    _ ≤ (5/27)*T*(U + log 65 / T) := mul_le_mul_of_nonneg_right hlt hn
    _ = (5/27)*(T*U + log 65) := by field_simp
    _ < _ := by linarith [log65]

#print axioms first_budget
#print axioms unit_cost
#print axioms first_cost
#print axioms last_budget
#print axioms log65
#print axioms last_cost
end Pressure
end HilbertPolya.Spectral.PrimeBands
