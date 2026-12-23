import Spectral.OperatorArithmeticIdentification
import Spectral.OperatorSignedFullSpectrum

/-! The full signed spectrum of the arithmetic quotient under the two-prime hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter
open scoped Topology

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticFullSpectrum

open OperatorEven OperatorKernelInv PowerRoot Arithmetic
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

variable {B : EvenSpace →L[ℂ] EvenSpace}
variable (hc : IsCompactOperator B)
variable (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))

include hc hB in
theorem spectrum_eq {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) :
    OperatorSignedFullSpectrum.fullSpectrum (H := EvenSpace) B = XiZeros := by
  ext z
  exact (OperatorSignedFullSpectrum.mem_iff (H := EvenSpace) hc z).trans
    (OperatorArithmeticIdentification.eigenvalue_iff_Xi hc hB bands z)

#print axioms spectrum_eq

end HilbertPolya.Spectral.Translation.OperatorArithmeticFullSpectrum
