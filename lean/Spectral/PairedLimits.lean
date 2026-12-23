import Spectral.VarianceStrip
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
Spectral pilot. See the last section of
manuscript/operator/vanishing-variance.md and C631.
The index i records an occurrence of an opposite pair. Distinct occurrences
may have the same parameter. Bool selects one of the two signs.
The variance estimates, operator interpretation and existence of the
original sum and product remain separate inputs.
-/

noncomputable section
namespace HilbertPolya.Spectral

variable {ι : Type*}

/-- Unbounded precisions may be witnessed separately at each occurrence. -/
def OccurrenceTests (s : ι → ℂ) : Prop :=
  ∀ i, ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ varianceTests (deficitKappa J) (s i)

def signedOccurrence (s : ι → ℂ) (x : ι × Bool) : ℂ :=
  if x.2 then -s x.1 else s x.1

/-- Orient each occurrence independently, keeping its original label. -/
def signIndex (s : ι → ℂ) (x : ι × Bool) : ι × Bool :=
  (x.1, if (s x.1).re < 0 then Bool.not x.2 else x.2)

theorem signIndex_twice (s : ι → ℂ) (x : ι × Bool) :
    signIndex s (signIndex s x) = x := by
  rcases x with ⟨i, b⟩
  by_cases h : (s i).re < 0 <;> simp [signIndex, h]

theorem signedOccurrence_at_signIndex {s : ι → ℂ} (h : OccurrenceTests s)
    (x : ι × Bool) :
    signedOccurrence s (signIndex s x) =
      signedOccurrence (fun i => (‖s i‖ : ℂ)) x := by
  rcases x with ⟨i, b⟩
  have hr : s i = ((s i).re : ℂ) := by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact im_eq_zero_of_varianceTests (h i)
  simp only [signedOccurrence, signIndex]
  rw [hr, Complex.ofReal_re,
    Complex.norm_real, Real.norm_eq_abs]
  by_cases hneg : (s i).re < 0
  · cases b <;> simp [hneg, abs_of_neg hneg]
  · cases b <;> simp [hneg, abs_of_nonneg (le_of_not_gt hneg)]

/-- Restrict the signed reindexing to the occurrences of any one value.
No distinctness assumption on the original labels or parameters. -/
def occurrenceFiberEquiv {s : ι → ℂ} (h : OccurrenceTests s) (z : ℂ) :
    {x : ι × Bool // signedOccurrence (fun i => (‖s i‖ : ℂ)) x = z} ≃
    {x : ι × Bool // signedOccurrence s x = z} where
  toFun x := ⟨signIndex s x.val, (signedOccurrence_at_signIndex h x.val).trans x.property⟩
  invFun x := ⟨signIndex s x.val, by
    rw [← signedOccurrence_at_signIndex h, signIndex_twice]
    exact x.property⟩
  left_inv x := Subtype.ext (signIndex_twice s x.val)
  right_inv x := Subtype.ext (signIndex_twice s x.val)

/-- Transfer an actual sum of signed test values on the paired index set. -/
theorem pairedTrace_hasSum_iff {s : ι → ℂ} (h : OccurrenceTests s) (f : ℂ → ℂ)
    (value : ℂ) :
    HasSum (fun i => f (‖s i‖ : ℂ) + f (-(‖s i‖ : ℂ))) value ↔
    HasSum (fun i => f (s i) + f (-s i)) value := by
  have heven : ∀ u : ℂ, f (-u) + f (-(-u)) = f u + f (-u) := by
    intro u
    rw [neg_neg, add_comm]
  have heq := radial_eq_of_varianceTests (s := s) h (fun u => f u + f (-u)) heven
  exact iff_of_eq (congrArg (fun g : ι → ℂ => HasSum g value) heq)

/-- Transfer the convergent normalized product even at a vanishing factor. -/
theorem pairedDeterminant_hasProd_iff {s : ι → ℂ} (h : OccurrenceTests s)
    (z value : ℂ) :
    HasProd (fun i => 1 - z ^ 2 * (modeWeight (s i) : ℂ)) value ↔
    HasProd (fun i => 1 - z ^ 2 * ((s i) ^ 2)⁻¹) value := by
  have heven : ∀ u : ℂ, 1 - z ^ 2 * ((-u) ^ 2)⁻¹ = 1 - z ^ 2 * (u ^ 2)⁻¹ := by
    intro u
    rw [neg_sq]
  have heq := radial_eq_of_varianceTests (s := s) h
    (fun u => 1 - z ^ 2 * (u ^ 2)⁻¹) heven
  simp only [modeWeight, Complex.ofReal_inv, Complex.ofReal_pow]
  exact iff_of_eq (congrArg (fun g : ι → ℂ => HasProd g value) heq)

#print axioms signIndex_twice
#print axioms signedOccurrence_at_signIndex
#print axioms occurrenceFiberEquiv
#print axioms pairedTrace_hasSum_iff
#print axioms pairedDeterminant_hasProd_iff

end HilbertPolya.Spectral
