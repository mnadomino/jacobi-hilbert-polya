import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! O11.2. The orthogonal eigenspaces of a compact positive injection give its
Hilbert sum. The coordinate space keeps each eigenspace with its full dimension. -/

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.OperatorEigenBasis

open Module End
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The positive real points of the complex spectrum. -/
abbrev Index (B : H →L[ℂ] H) := {r : ℝ // 0 < r ∧ (r : ℂ) ∈ spectrum ℂ B}

abbrev Fiber (B : H →L[ℂ] H) (r : Index B) : Submodule ℂ H :=
  eigenspace B.toLinearMap (r.val : ℂ)

abbrev Coords (B : H →L[ℂ] H) := lp (fun r : Index B => Fiber B r) 2

variable [CompleteSpace H] {B : H →L[ℂ] H}

/-- Positivity in terms of the adjoint and the quadratic form. -/
abbrev Positive (B : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint B ∧ ∀ x, 0 ≤ (inner ℂ x (B x)).re

theorem hasEigenvalue (hc : IsCompactOperator B) (r : Index B) :
    HasEigenvalue B.toLinearMap (r.val : ℂ) :=
  (hc.hasEigenvalue_iff_mem_spectrum (Complex.ofReal_ne_zero.mpr r.property.1.ne')).mpr
    r.property.2

theorem finiteDimensional (hc : IsCompactOperator B) (r : Index B) :
    FiniteDimensional ℂ (Fiber B r) :=
  ContinuousLinearMap.finite_dimensional_eigenspace hc _
    (Complex.ofReal_ne_zero.mpr r.property.1.ne')

private theorem index_of_hasEigenvalue (hc : IsCompactOperator B) (hp : Positive B)
    (hi : Function.Injective B)
    {z : ℂ} (hz : HasEigenvalue B.toLinearMap z) : ∃ r : Index B, (r.val : ℂ) = z := by
  obtain ⟨x, hx, hne⟩ := hz.exists_hasEigenvector
  have he : B x = z • x := mem_eigenspace_iff.mp hx
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hne (hi (by simpa using he))
  have him : z.im = 0 := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp.1
    have hh := congrArg Complex.im (hsym.conj_eigenvalue_eq_self hz)
    simp only [Complex.conj_im] at hh
    linarith
  have hre : (z.re : ℂ) = z := Complex.ext rfl (by simpa using him.symm)
  have hh := hp.2 x
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, ← hre] at hh
  change 0 ≤ ((z.re : ℂ) * (‖x‖ : ℂ) ^ 2).re at hh
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at hh
  have hnorm : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) _
  have hpos : 0 < z.re := by
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left hh hnorm) ?_
    intro hzre
    exact hz0 (by rw [← hre, ← hzre, Complex.ofReal_zero])
  have hs := (hc.hasEigenvalue_iff_mem_spectrum hz0).mp hz
  exact ⟨⟨z.re, hpos, hre.symm ▸ hs⟩, hre⟩

private theorem hilbertSum (hc : IsCompactOperator B) (hp : Positive B)
    (hi : Function.Injective B) :
    IsHilbertSum ℂ (fun r : Index B => Fiber B r) (fun r => (Fiber B r).subtypeₗᵢ) := by
  let (r : Index B) : CompleteSpace (Fiber B r) :=
    (B.isClosed_eigenspace (r.val : ℂ)).completeSpace_coe
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp.1
  refine IsHilbertSum.mkInternal _ (hsym.orthogonalFamily_eigenspaces.comp
    (fun _ _ h => Subtype.ext (Complex.ofReal_injective h))) ?_
  have hsup : (⨆ r : Index B, Fiber B r) = ⨆ z : ℂ, eigenspace B.toLinearMap z := by
    apply le_antisymm
    · exact iSup_le fun r => le_iSup (eigenspace B.toLinearMap) (r.val : ℂ)
    · apply iSup_le
      intro z
      by_cases hz : HasEigenvalue B.toLinearMap z
      · obtain ⟨r, rfl⟩ := index_of_hasEigenvalue hc hp hi hz
        exact le_iSup (Fiber B) r
      · rw [hasEigenvalue_iff, not_ne_iff] at hz
        rw [hz]
        exact bot_le
  rw [hsup, Submodule.topologicalClosure_eq_top_iff.mpr
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hsym)]

/-- The orthogonal spectral coordinates of a compact positive injective operator. -/
def equiv (hc : IsCompactOperator B) (hp : Positive B) (hi : Function.Injective B) :
    H ≃ₗᵢ[ℂ] Coords B := (hilbertSum hc hp hi).linearIsometryEquiv

theorem hasSum_equiv_symm (hc : IsCompactOperator B) (hp : Positive B)
    (hi : Function.Injective B) (u : Coords B) :
    HasSum (fun r : Index B => (u r : H)) ((equiv hc hp hi).symm u) :=
  (hilbertSum hc hp hi).hasSum_linearIsometryEquiv_symm u

@[simp] theorem equiv_symm_single (hc : IsCompactOperator B) (hp : Positive B)
    (hi : Function.Injective B) [DecidableEq (Index B)] (r : Index B) (v : Fiber B r) :
    (equiv hc hp hi).symm (lp.single 2 r v) = (v : H) :=
  (hilbertSum hc hp hi).linearIsometryEquiv_symm_apply_single v

variable (hc : IsCompactOperator B) (hp : Positive B) (hi : Function.Injective B)

/-- The bounded diagonal action of the positive eigenvalues in spectral coordinates. -/
def diagonal : Coords B →L[ℂ] Coords B :=
  (equiv hc hp hi).toContinuousLinearEquiv.toContinuousLinearMap ∘L B ∘L
    (equiv hc hp hi).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem diagonal_intertwine (x : H) :
    diagonal hc hp hi (equiv hc hp hi x) = equiv hc hp hi (B x) := by
  simp [diagonal]

private theorem norm_index_le (hc : IsCompactOperator B) (r : Index B) :
    ‖(r.val : ℂ)‖ ≤ ‖B‖ := by
  obtain ⟨x, hx, hne⟩ := (hasEigenvalue hc r).exists_hasEigenvector
  have h := B.le_opNorm x
  change ‖B x‖ ≤ _ at h
  rw [show B x = (r.val : ℂ) • x from mem_eigenspace_iff.mp hx, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hne)

theorem diagonal_apply (u : Coords B) (r : Index B) :
    diagonal hc hp hi u r = (r.val : ℂ) • u r := by
  let b : Coords B := (‖B‖ : ℂ) • u
  have hbound (s : Index B) : ‖(s.val : ℂ) • u s‖ ≤ ‖b s‖ := by
    change ‖(s.val : ℂ) • u s‖ ≤ ‖(‖B‖ : ℂ) • u s‖
    rw [norm_smul, norm_smul]
    have hn : ‖(‖B‖ : ℂ)‖ = ‖B‖ := by simp
    rw [hn]
    exact mul_le_mul_of_nonneg_right (norm_index_le hc s) (norm_nonneg _)
  let v : Coords B := ⟨fun s => (s.val : ℂ) • u s, (lp.memℓp b).mono' hbound⟩
  have hv : B ((equiv hc hp hi).symm u) = (equiv hc hp hi).symm v := by
    apply HasSum.unique _ (hasSum_equiv_symm hc hp hi v)
    convert (hasSum_equiv_symm hc hp hi u).mapL B using 1
    funext s
    exact (mem_eigenspace_iff.mp (u s).property).symm
  have h : diagonal hc hp hi u = v := by
    change equiv hc hp hi (B ((equiv hc hp hi).symm u)) = v
    rw [hv, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun w : Coords B => w r) h

theorem equiv_apply_operator (x : H) (r : Index B) :
    equiv hc hp hi (B x) r = (r.val : ℂ) • equiv hc hp hi x r := by
  rw [← diagonal_intertwine hc hp hi x, diagonal_apply]

#print axioms Index
#print axioms Fiber
#print axioms Coords
#print axioms Positive
#print axioms hasEigenvalue
#print axioms finiteDimensional
#print axioms equiv
#print axioms hasSum_equiv_symm
#print axioms equiv_symm_single
#print axioms diagonal
#print axioms diagonal_intertwine
#print axioms diagonal_apply
#print axioms equiv_apply_operator

end HilbertPolya.Spectral.OperatorEigenBasis
