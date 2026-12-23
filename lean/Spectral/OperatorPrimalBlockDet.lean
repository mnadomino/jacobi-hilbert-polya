import Mathlib.LinearAlgebra.Eigenspace.Zero
import Spectral.OperatorArithmeticMultiplicity

/-! F03.2: finite generalized-eigenvalue determinants for the original even operator. -/

noncomputable section
set_option autoImplicit false

open Module End

namespace HilbertPolya.Spectral.Translation.OperatorPrimalBlockDet

/-- The determinant of a scalar identity minus a scalar multiple of a
scalar-plus-nilpotent endomorphism, including when either scalar vanishes. -/
theorem det_one_sub_smul_of_nilpotent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (c μ : K) (N : End K V)
    (hN : IsNilpotent N) :
    LinearMap.det (1 - c • (μ • (1 : End K V) + N)) =
      (1 - c * μ) ^ finrank K V := by
  have h := (c • N).eval_charpoly (1 - c * μ)
  rw [(hN.smul c).charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X] at h
  change (1 - c * μ) ^ finrank K V =
    LinearMap.det ((1 - c * μ) • (1 : End K V) - c • N) at h
  refine Eq.trans (congrArg LinearMap.det ?_) h.symm
  rw [smul_add, smul_smul, sub_smul, one_smul, sub_sub]

/-- Restrict an endomorphism to its full generalized eigenspace. -/
def genBlock {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) (μ : K) : End K (genEigenspace f μ ⊤) :=
  f.restrict (mapsTo_genEigenspace_of_comm (Commute.refl _) μ ⊤)

/-- The determinant of `1 - c • f` on the full generalized eigenspace. -/
def genBlockDet {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) (μ c : K) : K :=
  LinearMap.det (1 - c • genBlock f μ)

set_option backward.isDefEq.respectTransparency false in
/-- Only the block is assumed finite-dimensional. -/
theorem genBlock_det {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) (μ c : K) [FiniteDimensional K (genEigenspace f μ ⊤)] :
    genBlockDet f μ c =
      (1 - c * μ) ^ finrank K (genEigenspace f μ ⊤) := by
  let W := genEigenspace f μ ⊤
  let N : End K W := genBlock f μ - μ • (1 : End K W)
  have hmaps : ∀ x ∈ W, (f - μ • (1 : End K V)) x ∈ W :=
    mapsTo_genEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ ⊤
  have hrestrict : N = (f - μ • (1 : End K V)).restrict hmaps := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  have hN : IsNilpotent N := by
    apply ((LinearMap.charpoly_nilpotent_tfae N).out 3 1).mp
    intro x
    obtain ⟨n, hn⟩ := mem_genEigenspace_top.mp x.property
    use n
    apply Subtype.ext
    rw [hrestrict, Module.End.pow_restrict]
    exact LinearMap.mem_ker.mp hn
  have hsplit : μ • (1 : End K W) + N = genBlock f μ := by
    dsimp [N]
    abel
  have he := det_one_sub_smul_of_nilpotent c μ N hN
  rwa [hsplit] at he

open Arithmetic OperatorEven OperatorKernelInv OperatorInvert

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

/-- The original even operator contributes the inverse-square factor with
exponent the order of the zero. -/
theorem primalBlock_det {s : ℂ} (hs : s ∈ XiZeros) (z : ℂ) :
    genBlockDet A.toLinearMap (inverseValue s) (z ^ 2) =
      (1 - z ^ 2 * inverseValue s) ^ XiOrder s := by
  have hdim := OperatorArithmeticMultiplicity.root_order hs
  have : FiniteDimensional ℂ (genEigenspace A.toLinearMap (inverseValue s) ⊤) :=
    FiniteDimensional.of_finrank_pos (hdim.symm ▸ (XiOrder_pos_iff s).mpr hs)
  rw [← hdim]
  exact genBlock_det A.toLinearMap (inverseValue s) (z ^ 2)

#print axioms det_one_sub_smul_of_nilpotent
#print axioms genBlock
#print axioms genBlockDet
#print axioms genBlock_det
#print axioms primalBlock_det

end HilbertPolya.Spectral.Translation.OperatorPrimalBlockDet
