import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false

namespace HilbertPolya.Spectral.OperatorEigenNorm

open Module End

/-- A uniform bound on the scalars of an operator on the eigenspaces of a compact
self-adjoint operator bounds its operator norm. The hypothesis includes the kernel. -/
theorem norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Q A : E →L[ℂ] E) (hQ : IsCompactOperator Q) (hQsa : IsSelfAdjoint Q)
    {ε : ℝ} (hε : 0 ≤ ε) (c : ℂ → ℂ) (hc : ∀ μ, ‖c μ‖ ≤ ε)
    (hA : ∀ μ (x : E), x ∈ eigenspace Q.toLinearMap μ → A x = c μ • x) :
    ‖A‖ ≤ ε := by
  let F : ℂ → Submodule ℂ E := eigenspace Q.toLinearMap
  let (μ : ℂ) : CompleteSpace (F μ) :=
    (Q.isClosed_eigenspace μ).completeSpace_coe
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQsa
  have hortho : OrthogonalFamily ℂ (fun μ => F μ) (fun μ => (F μ).subtypeₗᵢ) :=
    hsym.orthogonalFamily_eigenspaces
  have htotal : (⨆ μ, F μ).topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hQ hsym)
  have hsum := IsHilbertSum.mkInternal F hortho htotal.ge
  apply ContinuousLinearMap.opNorm_le_bound A hε
  intro x
  obtain ⟨u, rfl⟩ := hsum.surjective_isometry x
  let b : lp (fun μ => F μ) 2 := (ε : ℂ) • u
  have hcoord (μ : ℂ) : ‖c μ • u μ‖ ≤ ‖b μ‖ := by
    change ‖c μ • u μ‖ ≤ ‖(ε : ℂ) • u μ‖
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_right (hc μ) (norm_nonneg _)
  let v : lp (fun μ => F μ) 2 := ⟨fun μ => c μ • u μ, (lp.memℓp b).mono' hcoord⟩
  have heq : A (hortho.linearIsometry u) = hortho.linearIsometry v := by
    apply HasSum.unique _ (hortho.hasSum_linearIsometry v)
    convert (hortho.hasSum_linearIsometry u).mapL A using 1
    funext μ
    exact (hA μ (u μ : E) (u μ).property).symm
  change ‖A (hortho.linearIsometry u)‖ ≤ ε * ‖hortho.linearIsometry u‖
  rw [heq, hortho.linearIsometry.norm_map, hortho.linearIsometry.norm_map]
  calc
    ‖v‖ ≤ ‖b‖ := lp.norm_mono (by norm_num) hcoord
    _ = ε * ‖u‖ := by
      rw [show b = (ε : ℂ) • u from rfl, lp.norm_const_smul (by norm_num),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]

#check norm_le
#print axioms norm_le

end HilbertPolya.Spectral.OperatorEigenNorm
