import Spectral.GridData

/-! Translate one full-line coefficient bound for each actual prime.
Interchange the finite sums before charging their weights. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter
open scoped Classical
variable {q J l : ℕ}

def samples (q J : ℕ) (F : ℕ → ℝ → ℝ) : Weights q J :=
  fun l i j => F l (mid q J l i j)

def finiteSum (q J l : ℕ) (F : ℝ → ℝ) (u : ℝ) :=
  ∑ p ∈ primes q J l, weight p * F (Real.log p - bandTime q J l + u)

theorem exchange_grid (q J l : ℕ) (F : ℕ → ℝ → ℝ) (u : ℝ) :
    weighted (samples q J F) l u = finiteSum q J l (coeff q J l (F l)) u := by
  unfold weighted samples h finiteSum coeff
  simp only [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := shifts l) (t := primes q J l)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  split <;> simp [mul_comm]

theorem translate_error (D : Set ℝ) (f : ℝ → ℝ) (hf : Integrable f) (r c : ℝ) :
    IntegrableOn (fun u => c * f (r+u)) D ∧
    (∫ u in D, |c * f (r+u)|) ≤ |c| * ∫ x, |f x| := by
  have hp := measurePreserving_add_left (volume : Measure ℝ) r
  have hi : Integrable (fun u => f (r+u)) :=
    (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  refine ⟨(hi.const_mul c).integrableOn,?_⟩
  simp only [abs_mul,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (setIntegral_le_integral hi.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans_eq ?_
  exact hp.integral_comp (MeasurableEquiv.addLeft r).measurableEmbedding (fun x => |f x|)

theorem sum_error (q J l : ℕ) (F G : ℝ → ℝ) (hf : Integrable (fun x => F x - G x)) :
    IntegrableOn (fun u => finiteSum q J l F u - finiteSum q J l G u) (bandDomain q J l) ∧
    (∫ u in bandDomain q J l, |finiteSum q J l F u - finiteSum q J l G u|) ≤
      (∑ p ∈ primes q J l, |weight p|) * ∫ x, |F x - G x| := by
  let D := bandDomain q J l
  let s := primes q J l
  let f := fun x => F x - G x
  let g := fun (p : ℕ) (u : ℝ) => weight p * f (Real.log p - bandTime q J l + u)
  have hx (p : ℕ) := translate_error D f hf (Real.log p - bandTime q J l) (weight p)
  have hi (p : ℕ) : Integrable (g p) (volume.restrict D) := (hx p).1
  have eq (u : ℝ) : finiteSum q J l F u - finiteSum q J l G u = ∑ p ∈ s, g p u := by
    simp only [finiteSum,← Finset.sum_sub_distrib,← mul_sub,s,g,f]
  simp only [eq]
  have hs := integrable_finsetSum s fun p _ => hi p
  refine ⟨hs,?_⟩
  have hb := integrable_finsetSum s fun p _ => (hi p).abs
  have ht := integral_mono hs.abs hb (fun u => Finset.abs_sum_le_sum_abs (fun p => g p u) s)
  rw [integral_finsetSum s (fun p _ => (hi p).abs)] at ht
  rw [Finset.sum_mul]
  exact ht.trans (Finset.sum_le_sum fun p _ => (hx p).2)

#print axioms exchange_grid
#print axioms translate_error
#print axioms sum_error
end HilbertPolya.Spectral.PrimeBands
