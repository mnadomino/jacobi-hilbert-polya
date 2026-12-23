import Spectral.OperatorLimitFredholm
import Spectral.XiPairedProduct

set_option autoImplicit false
set_option maxHeartbeats 170000
noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticFredholm

open Arithmetic OperatorEven OperatorKernelInv PowerRoot OperatorXiDeterminant OperatorLimitFredholm

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The explicit self-adjointness predicate of the compression interface. -/
def SelfAdjointCompression (C : H →L[ℂ] H) : Prop := IsSelfAdjoint C

/-- Local uniform convergence to the product of the eigenvalues counted with multiplicity. -/
def CompressionConverges (C : H →L[ℂ] H) (hc : IsCompactOperator C) : Prop :=
  TendstoLocallyUniformly
    (fun s : Finset (Index C) => compressionDet hc s)
    (fun z : ℂ => ∏' i : Index C, (1 - z ^ 2 * (i.1.val : ℂ))) atTop

private theorem compression_value {C : H →L[ℂ] H} (hc : IsCompactOperator C)
    (hs : SelfAdjointCompression C)
    {z d : ℂ} (hp : HasProd (fun i : Index C => 1 - z ^ 2 * (i.1.val : ℂ)) d) :
    compressionLimit hc z = d :=
  compressionLimit_eq_of_hasProd hc hs hp

private theorem compression_converges {C : H →L[ℂ] H} (hc : IsCompactOperator C)
    (hs : SelfAdjointCompression C)
    (hu : Summable (fun i : Index C => ‖(i.1.val : ℂ)‖)) : CompressionConverges C hc :=
  tendstoLocallyUniformly_of_summable hc hs hu
end Generic

private abbrev evenNorm : NormedAddCommGroup EvenSpace := inferInstance
private abbrev evenInner : @InnerProductSpace ℂ EvenSpace Complex.instRCLike
    (@NormedAddCommGroup.toSeminormedAddCommGroup EvenSpace evenNorm) :=
  inferInstanceAs (InnerProductSpace ℂ EvenSpace)
private theorem evenComplete : @CompleteSpace EvenSpace
    (@PseudoMetricSpace.toUniformSpace EvenSpace
      (@SeminormedAddCommGroup.toPseudoMetricSpace EvenSpace
        (@NormedAddCommGroup.toSeminormedAddCommGroup EvenSpace evenNorm))) :=
  (even_closed Theta.reflect_K).completeSpace_coe
private abbrev HilbertEnd (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H
private abbrev EvenEnd := @HilbertEnd EvenSpace evenNorm evenInner
private abbrev Compact (B : EvenEnd) := IsCompactOperator B
private abbrev IsLimit (B : EvenEnd) :=
  Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B)

private abbrev SelfAdj (B : EvenEnd) :=
  @SelfAdjointCompression EvenSpace evenNorm evenInner evenComplete B
private abbrev CompressLimit (B : EvenEnd) (hc : Compact B) :=
  @compressionLimit EvenSpace evenNorm evenInner evenComplete B hc
private abbrev CompressConverges (B : EvenEnd) (hc : Compact B) :=
  @CompressionConverges EvenSpace evenNorm evenInner evenComplete B hc

private def compressionLabels (B : EvenEnd) :
    @Index EvenSpace evenNorm evenInner B ≃ LimitIndex B := Equiv.refl (LimitIndex B)

private theorem compressionLabel_product {B : EvenEnd} (hc : Compact B)
    (hB : IsLimit B) {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) (z : ℂ) :
    HasProd (fun i : @Index EvenSpace evenNorm evenInner B => 1 - z ^ 2 * (i.1.val : ℂ))
      (Xi z / Xi 0) := by
  obtain ⟨_, hp⟩ := @normalized_operator_products B hc hB p q bands z
  exact (compressionLabels B).hasProd_iff.mpr hp

private theorem compressionLabel_summable {B : EvenEnd} (hc : Compact B) (hB : IsLimit B) :
    Summable (fun i : @Index EvenSpace evenNorm evenInner B => ‖(i.1.val : ℂ)‖) :=
  (compressionLabels B).summable_iff.mpr (limit_summable hc hB)

set_option allowUnsafeReducibility true in
attribute [local irreducible] EvenSpace
attribute [local irreducible] spectrum SelfAdjointCompression CompressionConverges compressionLimit

theorem limit_compression_xi {B : EvenEnd} (hc : Compact B)
    (hs : SelfAdj B) (hB : IsLimit B)
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) (z : ℂ) :
    CompressLimit B hc z = Xi z / Xi 0 := by
  exact @compression_value EvenSpace evenNorm evenInner evenComplete B hc hs z (Xi z / Xi 0)
    (compressionLabel_product hc hB bands z)

theorem limit_compression_uniform {B : EvenEnd} (hc : Compact B)
    (hs : SelfAdj B) (hB : IsLimit B) : CompressConverges B hc := by
  exact @compression_converges EvenSpace evenNorm evenInner evenComplete B hc hs
    (compressionLabel_summable hc hB)
#print axioms limit_compression_xi
#print axioms limit_compression_uniform

end HilbertPolya.Spectral.Translation.OperatorArithmeticFredholm