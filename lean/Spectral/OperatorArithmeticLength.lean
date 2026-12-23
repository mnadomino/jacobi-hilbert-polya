import Spectral.OperatorArithmeticFullSpectrum
import Spectral.PrimePair

/-! Specialize the spectral identification to the manuscript's prescribed
exceptional-length hypothesis and its upstream arithmetic supply. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter
open scoped Topology

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticLength

open OperatorEven OperatorKernelInv PowerRoot Arithmetic PrimeBands
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

theorem bands_of_length {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (lp : 1000000 < p) (lq : 1000000 < q) (hn : p ≠ q)
    (lengths : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
      LengthBound J hp lp ∧ LengthBound J hq lq) : TwoBands XiZeros XiOrder p q := by
  refine ⟨hp, hq, hn, fun N => ?_⟩
  obtain ⟨J, hN, hJ, ep, eq⟩ := lengths N
  exact ⟨J, hN, (actual_estimates hp lp hJ ep).band, (actual_estimates hq lq hJ eq).band⟩

variable {B : EvenSpace →L[ℂ] EvenSpace}
variable (hc : IsCompactOperator B)
variable (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))

include hc hB in
theorem identification_of_length {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (lp : 1000000 < p) (lq : 1000000 < q) (hn : p ≠ q)
    (lengths : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ 100000 ≤ J ∧
      LengthBound J hp lp ∧ LengthBound J hq lq) :
    OperatorSignedFullSpectrum.fullSpectrum (H := EvenSpace) B = XiZeros ∧
      ∀ z ∈ XiZeros, OperatorSignedCounting.multiplicity (H := EvenSpace) B z = XiOrder z := by
  have bands := bands_of_length hp hq lp lq hn lengths
  exact ⟨OperatorArithmeticFullSpectrum.spectrum_eq hc hB bands,
    fun _ hz => OperatorArithmeticIdentification.multiplicity_Xi hc hB bands hz⟩

include hc hB in
theorem identification_of_supply (supply : ArithmeticSupply) :
    OperatorSignedFullSpectrum.fullSpectrum (H := EvenSpace) B = XiZeros ∧
      ∀ z ∈ XiZeros, OperatorSignedCounting.multiplicity (H := EvenSpace) B z = XiOrder z := by
  obtain ⟨p, q, hp, hq, lp, lq, hn, lengths⟩ := supply.lengths
  exact identification_of_length hc hB hp hq lp lq hn lengths

#print axioms bands_of_length
#print axioms identification_of_length
#print axioms identification_of_supply

end HilbertPolya.Spectral.Translation.OperatorArithmeticLength
