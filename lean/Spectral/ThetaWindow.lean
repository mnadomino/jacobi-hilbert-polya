import Spectral.FixedUnion

/-! Elementary partial summation on a fixed log interval. A single
jump at z contributes exactly one unit to (a,b] iff a < z ≤ b. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real
namespace ThetaWindow

def tail (z : ℝ) : ℝ → ℝ := (Ici z).indicator fun s => exp z * exp (-s)

theorem tail_integrable (a b z : ℝ) : IntegrableOn (tail z) (Icc a b) := by
  apply IntegrableOn.indicator _ measurableSet_Ici
  exact Continuous.integrableOn_Icc (by fun_prop)

theorem jump {a b : ℝ} (hab : a ≤ b) (z : ℝ) :
    (if z ∈ Ioc a b then (1:ℝ) else 0) =
      tail z b - tail z a + ∫ s in Icc a b, tail z s := by
  have hi : Icc a b ∩ Ici z = Icc (max a z) b := by
    ext s
    simp [and_assoc,and_left_comm,and_comm]
  unfold tail
  rw [setIntegral_indicator measurableSet_Ici,hi]
  by_cases hz : z ≤ b
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (max_le hab hz),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg exp,integral_exp]
    by_cases h : z ≤ a
    · simp [Set.indicator,h,hz,not_lt.mpr h]; ring
    · have id : exp z * exp (-z) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
      simp [Set.indicator,h,hz,lt_of_not_ge h,max_eq_right (le_of_not_ge h)]
      linarith
  · have h : ¬ z ≤ a := fun he => hz (he.trans hab)
    rw [Icc_eq_empty_of_lt ((lt_of_not_ge hz).trans_le (le_max_right a z))]
    simp [Set.indicator,h,hz]

def total (u : ℝ) :=
  exp (-u) * ∑' p : ℕ, if p.Prime ∧ log p ≤ u then (p : ℝ)*weight p else 0

def pulse (x : ℝ) (p : ℕ) (s : ℝ) :=
  if p.Prime then weight p * tail (log p + log x) s else 0

theorem pulse_integrable (a b x : ℝ) (p : ℕ) : IntegrableOn (pulse x p) (Icc a b) := by
  unfold pulse
  by_cases hp : p.Prime
  · simp only [hp,ite_true]
    exact (tail_integrable a b (log p + log x)).const_mul (weight p)
  · simp [hp]

theorem total_eq {x b s : ℝ} {N : ℕ} (hn : exp (b - log x) < N) (hs : s ≤ b) :
    total (s - log x) = ∑ p ∈ Finset.range N, pulse x p s := by
  unfold total
  rw [tsum_eq_sum (s := Finset.range N),Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime
    · have hr : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      simp only [pulse,hp,ite_true,true_and,tail,Set.indicator,mem_Ici,
        le_sub_iff_add_le,exp_add,exp_log hr]
      split
      · rw [show -(s-log x) = log x + -s by ring,exp_add]; ring
      · ring
    · simp [hp,pulse]
  · intro p hp
    apply ite_eq_right
    rintro ⟨hpr,hp'⟩
    have h : (p : ℝ) ≤ exp (b - log x) :=
      (log_le_iff_le_exp (by exact_mod_cast hpr.pos)).mp (by linarith)
    exact hp (Finset.mem_range.mpr (by exact_mod_cast h.trans_lt hn))

theorem total_integrable (a b x : ℝ) :
    IntegrableOn (fun s => total (s-log x)) (Icc a b) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (b-log x))
  have hi := integrable_finsetSum (Finset.range N) (f := pulse x)
    (fun p _ => pulse_integrable a b x p)
  exact hi.congr (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))]
      with s hs
    exact (total_eq hN hs.2).symm)

theorem summation {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    logMass (Ioc a b) 0 x = total (b-log x) - total (a-log x) +
      ∫ s in Icc a b, total (s-log x) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (b-log x))
  have he : (∫ s in Icc a b, total (s-log x)) =
      ∫ s in Icc a b, ∑ p ∈ Finset.range N, pulse x p s :=
    setIntegral_congr_fun measurableSet_Icc fun _ hs => total_eq hN hs.2
  rw [he, integral_finsetSum _ (f := pulse x) (fun p _ => pulse_integrable a b x p),
    total_eq hN le_rfl,total_eq hN hab,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    mass_finite (B := b) (fun _ h => h.2) _ _ (by simpa using hN : exp (b-log x-0) < N)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp only [pulse,hp,ite_true,true_and,add_zero,integral_const_mul]
    have h := congrArg (weight p * ·) (jump hab (log p + log x))
    rw [mul_ite,mul_one,mul_zero] at h
    rw [h]; ring
  · simp [pulse,hp]

#print axioms tail_integrable
#print axioms jump
#print axioms pulse_integrable
#print axioms total_eq
#print axioms total_integrable
#print axioms summation
end ThetaWindow
end HilbertPolya.Spectral.PrimeBands
