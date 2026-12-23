import Spectral.BandReality
import Spectral.OperatorConditionalIdentification

/-! Transfer the known normalized Xi product to the canonical limit under
spectral reality. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorRealSpectrum

open Filter Arithmetic OperatorEven OperatorKernelInv PowerRoot OperatorConditionalIdentification
open FredholmApproximation OperatorLimitFredholm OperatorXiDeterminant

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
private abbrev Limit : EvenEnd := canonicalLimit
private abbrev SpectralIndex := @Index EvenSpace evenNorm evenInner Limit

private def labels : SpectralIndex ≃ LimitIndex Limit := Equiv.refl _

private theorem product (real : ∀ z ∈ XiZeros, z.im = 0) (z : ℂ) :
    HasProd (fun i : SpectralIndex => 1 - z ^ 2 * (i.1.val : ℂ)) (Xi z / Xi 0) := by
  have tests := occurrenceTests_of_real (s := @repPair XiZeros XiOrder)
    (fun i => real _ i.1.property.1)
  exact labels.hasProd_iff.mpr ((limit_hasProd_iff canonicalLimit_compact
    tendsto_canonicalLimit z (Xi z / Xi 0)).mpr
    ((pairedDeterminant_hasProd_iff tests z (Xi z / Xi 0)).mpr (xi_paired_hasProd z)))

private theorem limitCompact : IsCompactOperator Limit := canonicalLimit_compact

private theorem limitPositive : @OperatorEigenBasis.Positive EvenSpace evenNorm evenInner evenComplete Limit :=
  @OperatorPositiveLimit.positive_limit EvenSpace evenNorm evenInner evenComplete ℕ atTop _
    (fun n => @Ck EvenSpace evenNorm evenInner evenComplete (n + 1) A) Limit
    tendsto_canonicalLimit (Eventually.of_forall fun n => @Ck_positive EvenSpace evenNorm
      evenInner evenComplete (n + 1) A)

private theorem limitInjective : Function.Injective Limit :=
  OperatorArithmeticSupport.limit_injective tendsto_canonicalLimit

private theorem limitSummable : Summable (fun i : SpectralIndex => ‖(i.1.val : ℂ)‖) :=
  labels.summable_iff.mpr (limit_summable canonicalLimit_compact tendsto_canonicalLimit)

set_option allowUnsafeReducibility true in
attribute [local irreducible] EvenSpace FredholmDet spectrum

theorem determinant (real : ∀ z ∈ XiZeros, z.im = 0) :
    @FredholmDet EvenSpace evenNorm evenInner Limit (fun z => Xi z / Xi 0) := by
  have equality : (fun z => ∏' i : SpectralIndex, (1 - z ^ 2 * (i.1.val : ℂ))) =
      fun z => Xi z / Xi 0 := funext fun z => (product real z).tprod_eq
  rw [← equality]
  exact @FredholmPositiveCut.fredholmDet EvenSpace evenNorm evenInner evenComplete Limit
    limitCompact limitPositive limitInjective limitSummable

#print axioms determinant

end HilbertPolya.Spectral.Translation.OperatorRealSpectrum
