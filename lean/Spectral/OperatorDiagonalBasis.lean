import Spectral.OperatorDiagonalDomain
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.OperatorDiagonalBasis

open OperatorDiagonalDomain Module Filter
open scoped InnerProductSpace Topology ENNReal

variable {ι : Type*} {E : ι → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
variable [∀ i, FiniteDimensional ℂ (E i)]

/-- Label a local orthonormal basis vector by its block and its index in that block. -/
abbrev Label (E : ι → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] :=
  Σ i, Fin (finrank ℂ (E i))

open Classical in
def vector (j : Label E) : lp E 2 :=
  lp.single 2 j.1 (stdOrthonormalBasis ℂ (E j.1) j.2)

theorem orthonormal_vector : Orthonormal ℂ (vector (E := E)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, u⟩ ⟨j, v⟩
  simp only [vector, lp.inner_single_left]
  by_cases h : j = i
  · subst j
    rw [lp.single_apply_self, orthonormal_iff_ite.mp
      (stdOrthonormalBasis ℂ (E i)).orthonormal u v]
    simp
  · rw [lp.single_apply_ne _ _ _ (Ne.symm h), inner_zero_right, ite_eq_right]
    exact fun he => h ((congrArg Sigma.fst he).symm)

theorem dense_span : (Submodule.span ℂ (Set.range (vector (E := E)))).topologicalClosure = ⊤ := by
  classical
  let M := Submodule.span ℂ (Set.range (vector (E := E)))
  have hs (i : ι) (x : E i) : lp.single 2 i x ∈ M := by
    let b := stdOrthonormalBasis ℂ (E i)
    have hsum := congrArg (lp.lsingle (𝕜 := ℂ) 2 i) (b.sum_repr x)
    rw [map_sum] at hsum
    change (∑ j, lp.lsingle (𝕜 := ℂ) 2 i (b.repr x j • b j)) =
      lp.single 2 i x at hsum
    rw [← hsum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem M _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)
  apply top_unique
  intro x _
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x) ?_
  exact Eventually.of_forall fun s => Submodule.sum_mem M (fun i _ => hs i (x i))

variable [∀ i, CompleteSpace (E i)]

/-- The complete orthonormal eigenbasis is assembled from all the finite blocks. -/
def basis : HilbertBasis (Label E) ℂ (lp E 2) :=
  HilbertBasis.mk (orthonormal_vector (E := E)) (dense_span (E := E)).ge

theorem eigenvector_basis (a : ι → ℝ) (j : Label E) :
    ∃ x : (diagonal (E := E) a).domain, (x : lp E 2) = basis j ∧
      diagonal a x = (a j.1 : ℂ) • (x : lp E 2) := by
  classical
  let v := stdOrthonormalBasis ℂ (E j.1) j.2
  refine ⟨⟨lp.single 2 j.1 v, single_mem a j.1 v⟩, ?_, ?_⟩
  · change vector j = basis j
    simp [basis]
  · apply Subtype.ext
    funext i
    change (a i : ℂ) • lp.single 2 j.1 v i =
      ((a j.1 : ℂ) • lp.single 2 j.1 v) i
    rw [diagonal_single, lp.single_smul]

#print axioms basis
#print axioms eigenvector_basis

end HilbertPolya.Spectral.OperatorDiagonalBasis