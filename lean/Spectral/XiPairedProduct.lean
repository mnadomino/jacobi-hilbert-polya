import Spectral.XiCutPairs
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-! The normalized Xi product, obtained from the finite divisor limit. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

open Complex Filter Metric
open scoped Topology Classical

namespace HilbertPolya.Spectral.Translation.OperatorXiDeterminant

open Arithmetic PrimeBands OperatorEven OperatorKernelInv PowerRoot
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

def pairedFactor (i : Occurrence) (z : ℂ) : ℂ := 1 - z ^ 2 * ((repPair i) ^ 2)⁻¹

theorem paired_uniform (r : ℝ) :
    HasProdUniformlyOn pairedFactor (fun z => Xi z / Xi 0) (closedBall 0 r) := by
  let a (i : Occurrence) : ℂ := ((repPair i) ^ 2)⁻¹
  let u (i : Occurrence) : ℝ := r ^ 2 * modeWeight (repPair i)
  let f (i : Occurrence) (z : ℂ) := -(z ^ 2) * a i
  have hu : Summable u := summable_occurrence.mul_left (r ^ 2)
  have hnorm (i : Occurrence) : ‖a i‖ = modeWeight (repPair i) := by
    simp [a, modeWeight]
  have hbd (i : Occurrence) (z : ℂ) (hz : z ∈ closedBall 0 r) : ‖f i z‖ ≤ u i := by
    have h := mem_closedBall.mp hz
    rw [dist_zero_right] at h
    dsimp [f, u]
    rw [norm_mul, norm_neg, norm_pow, hnorm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (by unfold modeWeight; positivity)
  have hc (i : Occurrence) : Continuous (f i) := by dsimp [f]; fun_prop
  have hp := hu.hasProdUniformlyOn_one_add (isCompact_closedBall (0 : ℂ) r)
    (Eventually.of_forall hbd) (fun i => (hc i).continuousOn)
  have he (i : Occurrence) (z : ℂ) : 1 + f i z = pairedFactor i z := by
    simp [f, a, pairedFactor, sub_eq_add_neg]
  simp only [he] at hp
  refine hp.congr_right fun z hz => ?_
  have h₁ := (hp.tendstoUniformlyOn.tendsto_at hz).comp occurrenceCut_tendsto
  have h₂ := (normalizedCut_uniform r).tendsto_at hz
  have hcut (R : ℝ) : (∏ i ∈ occurrenceCut R, pairedFactor i z) = normalizedCut R z :=
    (normalizedCut_paired R z).symm
  exact tendsto_nhds_unique ((Filter.tendsto_congr hcut).1 h₁) h₂

theorem xi_paired_locallyUniform :
    HasProdLocallyUniformly pairedFactor (fun z => Xi z / Xi 0) := by
  apply hasProdLocallyUniformly_of_forall_compact
  intro K hK
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
  exact (paired_uniform r).mono fun z hz => mem_closedBall_zero_iff.mpr (hr z hz)

theorem xi_paired_hasProd (z : ℂ) :
    HasProd (fun i : Occurrence => 1 - z ^ 2 * ((repPair i) ^ 2)⁻¹) (Xi z / Xi 0) :=
  xi_paired_locallyUniform.hasProd

theorem normalized_primal_product (z : ℂ) :
    HasProd (fun i : PrimalIndex => 1 - z ^ 2 * i.1.val) (Xi z / Xi 0) :=
  (primal_hasProd_iff z _).2 (xi_paired_hasProd z)

theorem normalized_operator_products {B : EvenSpace →L[ℂ] EvenSpace}
    (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B))
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) (z : ℂ) :
    HasProd (fun i : PrimalIndex => 1 - z ^ 2 * i.1.val) (Xi z / Xi 0) ∧
    HasProd (fun i : LimitIndex B => 1 - z ^ 2 * (i.1.val : ℂ)) (Xi z / Xi 0) :=
  normalized_hasProd hc hB bands z (xi_paired_hasProd z)

#print axioms xi_paired_locallyUniform
#print axioms xi_paired_hasProd
#print axioms normalized_primal_product
#print axioms normalized_operator_products

end HilbertPolya.Spectral.Translation.OperatorXiDeterminant