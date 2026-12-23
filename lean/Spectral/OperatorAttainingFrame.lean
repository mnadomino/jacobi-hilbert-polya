import Spectral.OperatorPrefixProduct
import Spectral.OperatorSingularPower

set_option autoImplicit false
noncomputable section
open Finset InnerProductSpace
open scoped ComplexConjugate

namespace HilbertPolya.Spectral.Translation.OperatorAttainingFrame

open OperatorApproximation OperatorSingularPower OperatorPrefixProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Every positive finite singular prefix is achieved by orthonormal input
and output frames of the same size. -/
theorem attaining_frame (T : E →L[ℂ] E) {m : ℕ}
    (hp : 0 < ∏ i : Fin m, singular T i) :
    ∃ x y : Fin m → E, Orthonormal ℂ x ∧ Orthonormal ℂ y ∧
      (∏ i : Fin m, singular T i) = ‖OperatorVolume.coefficientDet T x y‖ := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  let n := Module.finrank ℂ E
  have hpos (i : Fin m) : 0 < singular T i := by
    have hn := singular_nonneg T i
    by_contra! h
    have hz := le_antisymm h hn
    exact hp.ne' (prod_eq_zero (mem_univ i) hz)
  have hm : m ≤ n := by
    by_contra! h
    have hz : singular T n = 0 := by
      apply singular_eq_zero_of_rank T
      exact T.toLinearMap.rank_le_domain.trans_eq (Module.finrank_eq_rank ℂ E).symm
    exact (hpos ⟨n, h⟩).ne' hz
  let G : E →ₗ[ℂ] E := T.toLinearMap.adjoint ∘ₗ T.toLinearMap
  have hG : G.IsSymmetric := T.toLinearMap.isSymmetric_adjoint_comp_self
  let b := hG.eigenvectorBasis (n := n) rfl
  let μ := hG.eigenvalues (n := n) rfl
  have he (j : Fin n) : G (b j) = (μ j : ℂ) • b j :=
    hG.apply_eigenvectorBasis rfl j
  have hinner (x : E) : inner ℂ x (G x) = (↑(‖T x‖^2) : ℂ) := by
    change inner ℂ x (T.toLinearMap.adjoint (T x)) = _
    rw [LinearMap.adjoint_inner_right]
    exact (inner_self_eq_norm_sq_to_K (T x)).trans (Complex.ofReal_pow _ _).symm
  have hμ (j : Fin n) : 0 ≤ μ j := by
    have hh := hinner (b j)
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one j,
      RCLike.ofReal_one, one_pow, mul_one] at hh
    rw [Complex.ofReal_injective hh]
    exact sq_nonneg _
  have hprofile (x : E) : ‖T x‖^2 = ∑ j, μ j * ‖inner ℂ (b j) x‖^2 := by
    have hh := hinner x
    rw [← b.sum_inner_mul_inner x (G x)] at hh
    have hterm (j : Fin n) : inner ℂ x (b j) * inner ℂ (b j) (G x) =
        (↑(μ j * ‖inner ℂ (b j) x‖^2) : ℂ) := by
      rw [← inner_conj_symm x (b j), ← b.repr_apply_apply x j, ← b.repr_apply_apply (G x) j]
      have hj : b.repr (G x) j = (μ j : ℂ) * b.repr x j :=
        hG.eigenvectorBasis_apply_self_apply rfl x j
      rw [hj, Complex.ofReal_mul]
      calc
        _ = (μ j : ℂ) * (conj (b.repr x j) * b.repr x j) := by ring
        _ = _ := by rw [Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hterm, ← Complex.ofReal_sum] at hh
    exact (Complex.ofReal_injective hh).symm
  let lift : Fin m ↪ Fin n := Fin.castLEEmb hm
  let x := b ∘ lift
  have hx : Orthonormal ℂ x := b.orthonormal.comp lift lift.injective
  have hgram (i : Fin m) : T.adjoint (T (x i)) = ((singular T i : ℂ)^2) • x i := by
    have hi : singular T i = Real.sqrt (μ (lift i)) :=
      singular_eq_sqrt_of_profile T b μ hμ (hG.eigenvalues_antitone rfl) hprofile (lift i)
    change (T.adjoint.toLinearMap) (T (x i)) = _
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    change G (b (lift i)) = ((singular T i : ℂ)^2) • b (lift i)
    rw [he, hi, ← Complex.ofReal_pow, Real.sq_sqrt (hμ _)]
  obtain ⟨y, hy, hd⟩ := coefficient_eq_prefix_of_gram_frame T x hx hpos hgram
  exact ⟨x, y, hx, hy, hd.symm⟩

#check attaining_frame
#print axioms attaining_frame

end HilbertPolya.Spectral.Translation.OperatorAttainingFrame
