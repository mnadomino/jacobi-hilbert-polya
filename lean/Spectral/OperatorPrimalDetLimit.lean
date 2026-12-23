import Spectral.OperatorPrimalFiniteDet
import Spectral.XiPairedProduct

/-! F03.2: the locally uniform limit along the finite invariant root-space
restrictions of the original operator. -/

noncomputable section
set_option autoImplicit false

open Filter Metric
open scoped BigOperators Topology

namespace HilbertPolya.Spectral.Translation.OperatorPrimalDetLimit

open Arithmetic OperatorEven OperatorKernelInv OperatorInvert
  OperatorPrimalFiniteDet OperatorXiDeterminant PrimeBands

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

/-- The actual determinant of the restriction of `1 - z² • A` to the sum
of the full generalized eigenspaces indexed by the positive cutoff. -/
def primalCutDet (R : ℝ) (z : ℂ) : ℂ :=
  genSumDet A.toLinearMap
    (fun s : ↑(positiveCut R) => inverseValue s.val.val) (z ^ 2)

theorem primalCutDet_eq_normalizedCut (R : ℝ) (z : ℂ) :
    primalCutDet R z = normalizedCut R z := by
  classical
  have hinj : Function.Injective (fun s : ↑(positiveCut R) => inverseValue s.val.val) := by
    intro s t h
    apply Subtype.ext
    apply primalValues.injective
    exact Subtype.ext h
  let f (s : Representative) : ℂ := 1 - z ^ 2 * (s.val ^ 2)⁻¹
  calc
    primalCutDet R z =
        ∏ s : ↑(positiveCut R), (1 - z ^ 2 * inverseValue s.val.val) ^ XiOrder s.val.val :=
      primalFinite_det (fun s : ↑(positiveCut R) => s.val.val)
        (fun s => s.val.property.1) hinj z
    _ = ∏ s ∈ positiveCut R, f s ^ XiOrder s.val := by
      rw [Finset.prod_coe_sort (positiveCut R)
        (fun s : Representative => (1 - z ^ 2 * inverseValue s.val) ^ XiOrder s.val)]
      exact Finset.prod_congr rfl (fun s _ => by simp [f, inverseValue, pow_two])
    _ = ∏ i ∈ occurrenceCut R, (1 - z ^ 2 * ((repPair i) ^ 2)⁻¹) :=
      prod_pow_eq_prod_sigma (positiveCut R) (fun s => XiOrder s.val) f
    _ = normalizedCut R z := (normalizedCut_paired R z).symm

theorem primalCutDet_uniform (r : ℝ) :
    TendstoUniformlyOn primalCutDet (fun z => Xi z / Xi 0) atTop (closedBall 0 r) := by
  have h : primalCutDet = normalizedCut := funext fun R => funext (primalCutDet_eq_normalizedCut R)
  rw [h]
  exact normalizedCut_uniform r

theorem primalCutDet_locallyUniform :
    TendstoLocallyUniformly primalCutDet (fun z => Xi z / Xi 0) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  exact (primalCutDet_uniform r).mono fun z hz => mem_closedBall_zero_iff.mpr (hr z hz)

#print axioms primalCutDet
#print axioms primalCutDet_eq_normalizedCut
#print axioms primalCutDet_uniform
#print axioms primalCutDet_locallyUniform

end HilbertPolya.Spectral.Translation.OperatorPrimalDetLimit
