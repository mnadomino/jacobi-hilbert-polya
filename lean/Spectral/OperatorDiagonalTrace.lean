import Spectral.OperatorSections
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Trace-class calculus of an absolutely summable diagonal on a Hilbert basis. -/
set_option autoImplicit false
noncomputable section

open Filter Topology InnerProductSpace
open scoped BigOperators

namespace HilbertPolya.Spectral.Translation.OperatorDiagonalTrace

open OperatorApproximation OperatorMinMax

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def term (b : HilbertBasis ι ℂ H) (a : ι → ℂ) (i : ι) : H →L[ℂ] H :=
  rankOne ℂ (a i • b i) (b i)

omit [CompleteSpace H] in
theorem norm_term (b : HilbertBasis ι ℂ H) (a : ι → ℂ) (i : ι) :
    ‖term b a i‖ = ‖a i‖ := by
  have hb := b.orthonormal.norm_eq_one i
  rw [term, norm_rankOne, norm_smul, hb, mul_one, mul_one]

def diagonal (b : HilbertBasis ι ℂ H) (a : ι → ℂ) : H →L[ℂ] H :=
  ∑' i, term b a i

theorem diagonal_hasSum (b : HilbertBasis ι ℂ H) {a : ι → ℂ}
    (ha : Summable (fun i => ‖a i‖)) : HasSum (term b a) (diagonal b a) := by
  have h : Summable (fun i => ‖term b a i‖) := ha.congr (fun i => (norm_term b a i).symm)
  exact h.of_norm.hasSum

theorem diagonal_eigen (b : HilbertBasis ι ℂ H) {a : ι → ℂ}
    (ha : Summable (fun i => ‖a i‖)) (j : ι) :
    diagonal b a (b j) = a j • b j := by
  classical
  have h : HasSum (fun i => term b a i (b j)) (diagonal b a (b j)) :=
    (diagonal_hasSum b ha).mapL (ContinuousLinearMap.apply ℂ H (b j))
  have hi (i : ι) : term b a i (b j) = if i = j then a j • b j else 0 := by
    rw [term, rankOne_apply, orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs with e
    · subst i
      simp
    · simp
  simp_rw [hi] at h
  exact h.unique (hasSum_ite_eq j (a j • b j))

theorem trace_class (b : HilbertBasis ι ℂ H) {a : ι → ℂ}
    (ha : Summable (fun i => ‖a i‖)) : Summable (singular (diagonal b a)) := by
  refine summable_singular _ (B := ∑' i, ‖a i‖) (tsum_nonneg fun _ => norm_nonneg _) ?_
  intro m x y hx hy
  have h (j : Fin m) : HasSum (fun i => inner ℂ (y j) (term b a i (x j)))
      (inner ℂ (y j) (diagonal b a (x j))) :=
    ((diagonal_hasSum b ha).mapL (ContinuousLinearMap.apply ℂ H (x j))).mapL (innerSL ℂ (y j))
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ
    (fun j _ => (h j).norm)) ha.hasSum ?_
  filter_upwards with s
  refine le_trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have ho := OperatorNuclear.one hx hy (a i • b i) (b i)
  rw [norm_smul, b.orthonormal.norm_eq_one i, mul_one, mul_one] at ho
  exact ho

theorem diagonal_trace (b : HilbertBasis ι ℂ H) {a : ι → ℂ}
    (ha : Summable (fun i => ‖a i‖)) :
    HasSum (fun i => inner ℂ (b i) (diagonal b a (b i))) (∑' i, a i) := by
  classical
  have he (i : ι) : inner ℂ (b i) (diagonal b a (b i)) = a i := by
    rw [diagonal_eigen b ha, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]
    simp
  simp_rw [he]
  exact ha.of_norm.hasSum

#print axioms diagonal_hasSum
#print axioms diagonal_eigen
#print axioms trace_class
#print axioms diagonal_trace

end HilbertPolya.Spectral.Translation.OperatorDiagonalTrace
