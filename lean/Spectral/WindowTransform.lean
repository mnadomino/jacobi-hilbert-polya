import Spectral.ComplexMoment
import Spectral.WeilTest
import Spectral.TailMeasure
import Spectral.PoleEstimate

/-! The actual weighted window, at arbitrary complex frequency. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set
variable {q J : ℕ} {T : ℝ}

private theorem slice_eq (hq : q.Prime) (J : ℕ) (T y x : ℝ) (a : ℂ) :
    (kernel q J T (x-y) : ℂ) * Complex.exp (x * a) =
      ∫ t in Ioc (0:ℝ) (Real.log q), Normal.tilted (bandVariance J*T) (y+t) a x := by
  have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  unfold kernel Normal.tilted Normal.shape Normal.scale
  simp only [← sub_sub,integral_mul_const,integral_complex_ofReal,intervalIntegral.integral_of_le hp]

theorem kernel_int (hq : q.Prime) (hT : 0 < T) (J : ℕ) (y : ℝ) (a : ℂ) :
    Integrable (fun x : ℝ => (kernel q J T (x-y) : ℂ) * Complex.exp (x * a)) := by
  simp_rw [slice_eq hq]
  exact (Normal.joint (mul_pos (bandVariance_pos J) hT) (Real.log q) y a).integral_prod_left

theorem test_weighted (hq : q.Prime) (hT : 0 < T) (y : ℝ) :
    weightedL1 (test q J T y) := by
  have e (r : ℝ) : Integrable (fun x : ℝ => Real.exp (x*r) * test q J T y x) := by
    refine (kernel_int hq hT J y ((r - 1/2 : ℝ) : ℂ)).re.congr ?_
    filter_upwards with x
    change ((kernel q J T (x-y) : ℂ) * Complex.exp (x * ((r-1/2:ℝ) : ℂ))).re = _
    rw [← Complex.ofReal_mul,← Complex.ofReal_exp,← Complex.ofReal_mul,Complex.ofReal_re,
      test,← mul_assoc,← Real.exp_add,mul_comm]
    ring_nf
  unfold weightedL1
  have hc : Continuous (fun x : ℝ => Real.exp |x| * test q J T y x) := by
    unfold test
    have := Normal.continuous_kernel q J T
    fun_prop
  refine ((e 1).norm.add (e (-1)).norm).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  simp only [mul_one,mul_neg_one]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (norm_nonneg _)

private theorem integrand (q J : ℕ) (T y x : ℝ) (s : ℂ) :
    (test q J T y x : ℂ) * Complex.exp (x * (Complex.I * s)) =
      (kernel q J T (x-y) : ℂ) * Complex.exp (x * detectionAlpha s) := by
  rw [test,Complex.ofReal_mul,mul_comm (↑(Real.exp _):ℂ),mul_assoc,Complex.ofReal_exp,
    ← Complex.exp_add,detectionAlpha]
  push_cast
  ring_nf

theorem transform_int (hq : q.Prime) (hT : 0 < T) (J : ℕ) (y : ℝ) (s : ℂ) :
    Integrable (fun x : ℝ => (test q J T y x : ℂ) * Complex.exp (x * (Complex.I * s))) := by
  simp_rw [integrand]
  exact kernel_int hq hT J y _

theorem transform_test (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) (s : ℂ) :
    transform (test q J T (T+δ)) s =
      gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ s := by
  have hv := mul_pos (bandVariance_pos J) hT
  have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
  unfold transform
  simp_rw [integrand,slice_eq hq]
  rw [integral_integral_swap (Normal.joint hv (Real.log q) (T+δ) (detectionAlpha s))]
  simp_rw [Normal.moment hv]
  simp only [gaussianTerm,Nat.cast_one,one_mul,periodMultiplier,intervalIntegral.integral_of_le hp]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem transform_pole (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    (transform (test q J T (T+δ)) (-Complex.I/2)).re = Real.log q := by
  rw [transform_test hq hT,main_pole]

#print axioms test_weighted
#print axioms transform_int
#print axioms transform_test
#print axioms transform_pole
end HilbertPolya.Spectral.PrimeBands
