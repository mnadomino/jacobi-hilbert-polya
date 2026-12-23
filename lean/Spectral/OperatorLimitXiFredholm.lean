import Spectral.FredholmPositiveCut
import Spectral.OperatorPrimalFredholm
import Spectral.OperatorArithmeticFredholm
import Spectral.OperatorArithmeticSupport
import Spectral.OperatorPositiveLimit

/-! The two actual even operators have the same approximation-independent determinant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

namespace HilbertPolya.Spectral.Translation.OperatorLimitXiFredholm

open Filter
open scoped Topology
open Arithmetic OperatorEven OperatorKernelInv PowerRoot OperatorXiDeterminant
open FredholmApproximation OperatorLimitFredholm

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem pos_of_power_limit {F B : H →L[ℂ] H}
    (hB : Tendsto (fun n : ℕ => Ck (n + 1) F) atTop (𝓝 B)) :
    OperatorEigenBasis.Positive B :=
  OperatorPositiveLimit.positive_limit hB
    (Eventually.of_forall fun n => Ck_positive (n + 1) F)

private theorem fredholm_of_products {B : H →L[ℂ] H} (hc : IsCompactOperator B)
    (hp : OperatorEigenBasis.Positive B) (hi : Function.Injective B)
    (hu : Summable (fun i : Index B => ‖(i.1.val : ℂ)‖))
    {d : ℂ → ℂ} (hd : ∀ z, HasProd (fun i : Index B => 1 - z ^ 2 * (i.1.val : ℂ)) (d z)) :
    FredholmDet B d := by
  have he : (fun z => ∏' i : Index B, (1 - z ^ 2 * (i.1.val : ℂ))) = d :=
    funext fun z => (hd z).tprod_eq
  rw [← he]
  exact FredholmPositiveCut.fredholmDet hc hp hi hu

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
private abbrev pinnedA : EvenEnd := A
private abbrev IsLimit (B : EvenEnd) :=
  Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B)
private abbrev Compact (B : EvenEnd) := IsCompactOperator B
private abbrev ActualFredholm (B : EvenEnd) (d : ℂ → ℂ) : Prop :=
  @FredholmDet EvenSpace evenNorm evenInner B d
private def labels (B : EvenEnd) :
    @Index EvenSpace evenNorm evenInner B ≃ LimitIndex B := Equiv.refl (LimitIndex B)

private theorem pinnedPositive {B : EvenEnd} (hB : IsLimit B) :
    @OperatorEigenBasis.Positive EvenSpace evenNorm evenInner evenComplete B :=
  @pos_of_power_limit EvenSpace evenNorm evenInner evenComplete pinnedA B hB

private theorem pinnedInjective {B : EvenEnd} (hB : IsLimit B) : Function.Injective B :=
  OperatorArithmeticSupport.limit_injective hB

private theorem pinnedSummable {B : EvenEnd} (hc : Compact B) (hB : IsLimit B) :
    Summable (fun i : @Index EvenSpace evenNorm evenInner B => ‖(i.1.val : ℂ)‖) :=
  (labels B).summable_iff.mpr (limit_summable hc hB)

private theorem pinnedProducts {B : EvenEnd} (hc : Compact B) (hB : IsLimit B)
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) (z : ℂ) :
    HasProd (fun i : @Index EvenSpace evenNorm evenInner B => 1 - z ^ 2 * (i.1.val : ℂ))
      (Xi z / Xi 0) :=
  (labels B).hasProd_iff.mpr (normalized_operator_products hc hB bands z).2

private theorem pinnedPrimal : ActualFredholm pinnedA (fun z => Xi z / Xi 0) :=
  OperatorPrimalFredholm.primal_fredholm_xi

set_option allowUnsafeReducibility true in
attribute [local irreducible] EvenSpace
attribute [local irreducible] FredholmDet spectrum

theorem limit_fredholm_xi {B : EvenEnd} (hc : Compact B) (hB : IsLimit B)
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) :
    ActualFredholm B (fun z => Xi z / Xi 0) :=
  @fredholm_of_products EvenSpace evenNorm evenInner evenComplete B hc (pinnedPositive hB)
    (pinnedInjective hB) (pinnedSummable hc hB) _ (fun z => pinnedProducts hc hB bands z)

theorem arithmetic_fredholm_both {B : EvenEnd} (hc : Compact B) (hB : IsLimit B)
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) :
    ActualFredholm pinnedA (fun z => Xi z / Xi 0) ∧
      ActualFredholm B (fun z => Xi z / Xi 0) :=
  ⟨pinnedPrimal, limit_fredholm_xi hc hB bands⟩

#print axioms limit_fredholm_xi
#print axioms arithmetic_fredholm_both

end HilbertPolya.Spectral.Translation.OperatorLimitXiFredholm
