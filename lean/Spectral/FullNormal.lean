import Spectral.NormalKernel
import Spectral.TailSum
import Spectral.TailMeasure
import Spectral.TailLimit
import Spectral.Refinement

/-! Detection §6.1. Full Gaussian approximation with the very same
selection as in the exceptional-length test. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open Filter MeasureTheory Set
variable {q J : ℕ}

def constant (q : ℕ) : ℝ :=
  2 * Real.log q * ∑' p : ℕ, (1 / (p:ℝ)^2)

theorem uniform_error (hq : q.Prime) (hJ : 100000 ≤ J) :
    ∀ᶠ l : ℕ in atTop, ∀ u ∈ bandDomain q J l,
      Summable (term q J (bandTime q J l) u) ∧
      |finiteSum q J l (distributed q (law q J) l) u - smooth q J (bandTime q J l) u| ≤
        constant q * Real.exp (-(bandTime q J l)) := by
  filter_upwards [weighted_error hq hJ, eventual (J := J) hq] with l hw hc
  intro u hu
  unfold constant
  rw [mul_right_comm]
  apply sum_error_exp hq hw.1 hc hu
  intro p
  by_cases hp : p.Prime
  · simpa only [cut,term,hp,↓reduceIte] using hw.2 u hu p hp
  · simp only [cut,term,hp,↓reduceIte,sub_zero,abs_zero]
    have hP := Real.log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast hq.pos)
    positivity

theorem tail (hq : q.Prime) (hJ : 100000 ≤ J) :
    Small q J (fun l u => finiteSum q J l (distributed q (law q J) l) u -
      smooth q J (bandTime q J l) u) := by
  apply small_exp hq hJ (constant q)
  filter_upwards [uniform_error hq hJ, eventual (J := J) hq] with l h hc
  exact ⟨measurable_diff hc (fun u hu => (h u hu).1), fun u hu => (h u hu).2⟩

theorem approximation (hq : q.Prime) (hJ : 100000 ≤ J)
    {b : Selection q J} (hb : ∀ᶠ l in atTop, Certified b (law q J) l) :
    Small q J (fun l u => selected b l u - smooth q J (bandTime q J l) u) :=
  combine_errors (selected_normal hq hJ hb) (h := fun l => smooth q J (bandTime q J l))
    (tail hq hJ)

theorem approx (hq : q.Prime) (hJ : 100000 ≤ J)
    {b : Selection q J} (hb : ∀ᶠ l in atTop, Certified b (law q J) l) :
    ∀ᶠ l : ℕ in atTop,
      IntegrableOn (fun u => |selected b l u - smooth q J (bandTime q J l) u|) (bandDomain q J l) ∧
      (∫ u in bandDomain q J l, |selected b l u - smooth q J (bandTime q J l) u|) ≤
        1 / bandM q J l :=
  selected_approx hq hJ hb (tail hq hJ)

open Refinement in
theorem first_approx (hq : q.Prime) (hJ : 100000 ≤ J)
    (F : ∀ l, Routine q J l) (start : ℕ)
    (conv : ∀ l, start ≤ l → 0 < l → Converges (F l))
    (valid : ∀ᶠ l in atTop, Valid (F l)) :
    Small q J (fun l u => selected (selection hq.pos F start conv) l u -
      smooth q J (bandTime q J l) u) :=
  approximation hq hJ (certified hq.pos F start conv valid)

#print axioms uniform_error
#print axioms tail
#print axioms approximation
#print axioms approx
#print axioms first_approx
end HilbertPolya.Spectral.PrimeBands.Normal
