import Spectral.OperatorPrimalFiniteDet
import Spectral.XiCutPairs
import Spectral.OperatorSections

/-! The invariant Xi cutoffs of the original even operator are dense and
their orthogonal compressions converge in trace norm. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Module End
open scoped Topology

namespace HilbertPolya.Spectral.Translation.OperatorPrimalCutDense

open Arithmetic OperatorEven OperatorKernelInv OperatorInvert OperatorXiDeterminant
open OperatorApproximation OperatorNuclear
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

def blocks (R : ℕ) : Submodule ℂ EvenSpace :=
  ⨆ i : positiveCut (R : ℝ), genEigenspace A.toLinearMap (inverseValue i.val.val) ⊤

instance (R : ℕ) : FiniteDimensional ℂ (blocks R) := by
  classical
  let (i : positiveCut (R : ℝ)) : FiniteDimensional ℂ
      (genEigenspace A.toLinearMap (inverseValue i.val.val) ⊤) :=
    FiniteDimensional.of_finrank_pos
      ((OperatorArithmeticMultiplicity.root_order i.val.property.1).symm ▸
        (XiOrder_pos_iff _).mpr i.val.property.1)
  unfold blocks
  infer_instance

theorem blocks_mono : Monotone blocks := by
  intro R T hRT
  unfold blocks
  apply iSup_le
  intro i
  have hsub : i.val ∈ positiveCut (T : ℝ) :=
    (mem_positiveCut _ _).2 ((mem_positiveCut _ _).1 i.property |>.trans
      (by exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hRT) (by norm_num)))
  exact le_iSup (fun j : positiveCut (T : ℝ) => genEigenspace A.toLinearMap
    (inverseValue j.val.val) ⊤) ⟨i.val, hsub⟩

theorem blocks_total : (⨆ R, blocks R).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← OperatorArithmetic.primal]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro x ⟨s, hs, hne, n, hn⟩
  let μ : NonzeroSpectrum := ⟨inverseValue s, (OperatorArithmetic.spectrum_iff hne).2 ⟨s, hs, rfl⟩, hne⟩
  let u := primalValues.symm μ
  have hu : inverseValue u.val = inverseValue s :=
    congrArg (fun a : NonzeroSpectrum => a.val) (primalValues.apply_symm_apply μ)
  obtain ⟨R, hR⟩ := exists_nat_ge ‖u.val‖
  have hmem : u ∈ positiveCut (R : ℝ) := (mem_positiveCut _ _).2 (by
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    linarith)
  apply (le_iSup blocks R)
  apply (le_iSup (fun i : positiveCut (R : ℝ) => genEigenspace A.toLinearMap
    (inverseValue i.val.val) ⊤) ⟨u, hmem⟩)
  change x ∈ genEigenspace A.toLinearMap (inverseValue u.val) ⊤
  rw [hu]
  exact mem_genEigenspace_top.mpr ⟨n, LinearMap.mem_ker.mpr hn⟩

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compression errors have summable singular values and tend to zero in their sum. -/
def TraceCompression (S : ℕ → Submodule ℂ H) [∀ n, FiniteDimensional ℂ (S n)]
    (T : H →L[ℂ] H) : Prop :=
  (∀ n, Summable (singular (err (S n).starProjection T))) ∧
    Tendsto (fun n => traceSum (err (S n).starProjection T)) atTop (𝓝 0)

private abbrev NuclearData (T : H →L[ℂ] H) : Prop :=
  ∃ u v : ℕ → H, Summable (fun n => ‖u n‖ * ‖v n‖) ∧
    HasSum (fun n => InnerProductSpace.rankOne ℂ (u n) (v n)) T

private theorem trace_compress (S : ℕ → Submodule ℂ H) [∀ n, FiniteDimensional ℂ (S n)]
    (hmono : Monotone S) (hdense : (⨆ n, S n).topologicalClosure = ⊤)
    (T : H →L[ℂ] H)
    (hnuclear : NuclearData T) : TraceCompression S T := by
  obtain ⟨u, v, hu, ht⟩ := hnuclear
  obtain ⟨b, hb, h⟩ := compress (fun n => (S n).starProjection)
    (fun n => (S n).inner_starProjection_left_eq_right)
    (fun n => (S n).norm_starProjection_apply_le)
    (fun x => Submodule.starProjection_tendsto_self S hmono x hdense.ge) hu ht
  exact OperatorSections.vanishing hb h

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
private abbrev PinnedSubmodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Submodule ℂ H
private abbrev PinnedOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H
private abbrev pinnedBlocks (n : ℕ) : @PinnedSubmodule EvenSpace evenNorm evenInner := blocks n
private abbrev pinnedA : @PinnedOperator EvenSpace evenNorm evenInner := A
private theorem finiteBlocks (n : ℕ) : FiniteDimensional ℂ (pinnedBlocks n) := inferInstance
private theorem pinnedMono : Monotone pinnedBlocks := blocks_mono
private theorem pinnedTotal : (⨆ n, pinnedBlocks n).topologicalClosure = ⊤ := blocks_total
private theorem nuclearA : @NuclearData EvenSpace evenNorm evenInner pinnedA := OperatorArithmetic.nuclear

private abbrev ActualTraceCompression : Prop :=
  @TraceCompression EvenSpace evenNorm evenInner pinnedBlocks finiteBlocks pinnedA

set_option allowUnsafeReducibility true in
attribute [local irreducible] EvenSpace
attribute [local irreducible] TraceCompression

theorem compression_traceNorm : ActualTraceCompression :=
  @trace_compress EvenSpace evenNorm evenInner evenComplete pinnedBlocks finiteBlocks
    pinnedMono pinnedTotal pinnedA nuclearA
#print axioms blocks_total
#print axioms compression_traceNorm

end HilbertPolya.Spectral.Translation.OperatorPrimalCutDense