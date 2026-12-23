import Spectral.OperatorLimitSupport
import Spectral.OperatorQuotientLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Module End
open scoped Topology ComplexConjugate

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticSupport

open OperatorEven OperatorKernelInv OperatorInvert OperatorArithmetic PowerRoot Arithmetic
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

theorem adjoint_root_span :
    (⨆ z : {z : ℂ // z ≠ 0},
      genEigenspace (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EvenSpace) (F := EvenSpace) A).toLinearMap
        z.val ⊤).topologicalClosure = ⊤ := by
  let D := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EvenSpace) (F := EvenSpace) A
  apply top_unique
  rw [← OperatorArithmetic.dual]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro x ⟨s, _, hs, n, hn⟩
  apply (le_iSup (fun z : {z : ℂ // z ≠ 0} => genEigenspace D.toLinearMap z.val ⊤)
    ⟨conj (inverseValue s), hs⟩)
  exact mem_genEigenspace_top.mpr ⟨n, hn⟩

theorem limit_injective {B : EvenSpace →L[ℂ] EvenSpace}
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B)) :
    Function.Injective B := by
  have hs := OperatorLimitSupport.support (H := EvenSpace) OperatorArithmetic.compact hB
  have hk := hs.trans adjoint_root_span
  change Function.Injective B.toLinearMap
  exact LinearMap.ker_eq_bot.mp ((Submodule.orthogonal_eq_top_iff (𝕜 := ℂ) (E := EvenSpace) B.toLinearMap.ker).mp hk)

#print axioms adjoint_root_span
#print axioms limit_injective
end HilbertPolya.Spectral.Translation.OperatorArithmeticSupport