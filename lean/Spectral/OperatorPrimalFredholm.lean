import Spectral.FredholmApproximation
import Spectral.FredholmCompression
import Spectral.OperatorPrimalCutDense
import Spectral.OperatorPrimalDetLimit

/-! The original even operator has the normalized Xi Fredholm determinant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

namespace HilbertPolya.Spectral.Translation.OperatorPrimalFredholm

open Filter Module End
open scoped Topology InnerProductSpace
open FredholmApproximation FredholmCompression FredholmTransfer OperatorApproximation
open OperatorPrimalCutDense OperatorPrimalDetLimit OperatorPrimalFiniteDet

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem summable_of_nuclear (F : H →L[ℂ] H)
    {u v : ℕ → H} (hu : Summable (fun n => ‖u n‖ * ‖v n‖))
    (hf : HasSum (fun n => InnerProductSpace.rankOne ℂ (u n) (v n)) F) :
    Summable (singular F) :=
  OperatorMinMax.summable_singular F
    (tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ _ _ hx hy => OperatorNuclear.full hx hy hu hf)

omit [CompleteSpace H] in
private theorem det_blocks {I : Type*} [Fintype I] (F : H →L[ℂ] H)
    (μ : I → ℂ) [FiniteDimensional ℂ (⨆ i : I, genEigenspace F.toLinearMap (μ i) ⊤ : Submodule ℂ H)]
    (z : ℂ) :
    detAt (compress (⨆ i : I, genEigenspace F.toLinearMap (μ i) ⊤) F) z =
      genSumDet F.toLinearMap μ (z ^ 2) := by
  have hF : ∀ x ∈ ⨆ i : I, genEigenspace F.toLinearMap (μ i) ⊤, F x ∈
      ⨆ i : I, genEigenspace F.toLinearMap (μ i) ⊤ :=
    mapsTo_iSup F.toLinearMap _ (fun i _ hx =>
      mapsTo_genEigenspace_of_comm (Commute.refl F.toLinearMap) (μ i) ⊤ hx)
  rw [detAt_eq_restrict _ _ hF]
  unfold genSumDet
  congr 1

omit [CompleteSpace H] in
private theorem from_cuts (S : ℕ → Submodule ℂ H) [∀ n, FiniteDimensional ℂ (S n)]
    (A : H →L[ℂ] H) (ha : Summable (singular A))
    (hS : TraceCompression S A) {d : ℂ → ℂ}
    (hd : TendstoLocallyUniformly (fun n => detAt (compress (S n) A)) d atTop) :
    FredholmDet A d := by
  let (n : ℕ) : FiniteDimensional ℂ (compress (S n) A).toLinearMap.range := inferInstance
  exact of_reference ha (fun n => compress (S n) A) hS hd

end Generic

open Arithmetic OperatorEven OperatorKernelInv OperatorInvert OperatorXiDeterminant

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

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
private abbrev HilbertSubmodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Submodule ℂ H
private abbrev pinnedA : @HilbertEnd EvenSpace evenNorm evenInner := A
private abbrev pinnedBlocks (n : ℕ) : @HilbertSubmodule EvenSpace evenNorm evenInner := blocks n
private theorem finiteBlocks (n : ℕ) : FiniteDimensional ℂ (pinnedBlocks n) := inferInstance

private theorem primal_cut_compress (n : ℕ) (z : ℂ) :
    detAt (@compress EvenSpace evenNorm evenInner (pinnedBlocks n) inferInstance pinnedA) z =
      primalCutDet (n : ℝ) z :=
  @det_blocks EvenSpace evenNorm evenInner (positiveCut (n : ℝ)) _ pinnedA
    (fun i => inverseValue i.val.val) (finiteBlocks n) z

private abbrev traceCompression :=
  @TraceCompression EvenSpace evenNorm evenInner pinnedBlocks finiteBlocks pinnedA
private theorem pinnedCompression : traceCompression := compression_traceNorm

private theorem pinnedSummable : Summable (@singular EvenSpace EvenSpace evenNorm _ evenNorm _ pinnedA) := by
  obtain ⟨u, v, hu, ht⟩ := OperatorArithmetic.nuclear
  exact @summable_of_nuclear EvenSpace evenNorm evenInner evenComplete pinnedA u v hu ht

private theorem pinnedUniform :
    TendstoLocallyUniformly
      (fun n => detAt (@compress EvenSpace evenNorm evenInner (pinnedBlocks n) inferInstance pinnedA))
      (fun z => Xi z / Xi 0) atTop := by
  have he : (fun n => detAt (@compress EvenSpace evenNorm evenInner (pinnedBlocks n)
      inferInstance pinnedA)) = fun n : ℕ => primalCutDet (n : ℝ) :=
    funext fun n => funext (primal_cut_compress n)
  rw [he]
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  have h := tendstoLocallyUniformly_iff_forall_isCompact.mp primalCutDet_locallyUniform K hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  exact tendsto_natCast_atTop_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)

private abbrev ActualFredholm (d : ℂ → ℂ) : Prop :=
  @FredholmDet EvenSpace evenNorm evenInner pinnedA d

set_option allowUnsafeReducibility true in
attribute [local irreducible] EvenSpace
attribute [local irreducible] FredholmDet TraceCompression

theorem primal_fredholm_xi : ActualFredholm (fun z => Xi z / Xi 0) :=
  @from_cuts EvenSpace evenNorm evenInner pinnedBlocks finiteBlocks pinnedA
    pinnedSummable pinnedCompression _ pinnedUniform

#print axioms primal_cut_compress
#print axioms primal_fredholm_xi

end HilbertPolya.Spectral.Translation.OperatorPrimalFredholm
