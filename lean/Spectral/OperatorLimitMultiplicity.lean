import Spectral.OperatorPrimalRiesz
import Spectral.OperatorRootSums
import Spectral.OperatorBandCount
import Spectral.OperatorLimitSupport

set_option autoImplicit false
open Filter Metric spectrum Set Module End
open scoped Topology BigOperators

namespace HilbertPolya.Spectral.OperatorLimitMultiplicity

open OperatorBandCount
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem no_root_off_spectrum {T : H →L[ℂ] H} (hc : IsCompactOperator T)
    {z : ℂ} (hz : z ≠ 0) (h : z ∉ spectrum ℂ T) :
    genEigenspace T.toLinearMap z ⊤ ≤ ⊥ := by
  have he : ¬ HasEigenvalue T.toLinearMap z :=
    fun hx => h ((IsCompactOperator.hasEigenvalue_iff_mem_spectrum hc hz).1 hx)
  intro x hx
  suffices hzero : x = 0 by simp [hzero]
  apply OperatorRootSplit.root_eq_zero_on (V := ⊤) (fun _ _ => Submodule.mem_top)
    (fun y _ hy => by
      by_contra h0
      exact he (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hy,h0⟩))
    Submodule.mem_top hx

theorem range_eq_above {T : H →L[ℂ] H} (hc : IsCompactOperator T) {r : ℝ}
    (hr : 0 < r) (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    (Contours.outer r T).toLinearMap.range =
      ⨆ z : above T r, genEigenspace T.toLinearMap z.val ⊤ := by
  rw [OperatorPrimalRiesz.range_eq_roots hc hr h]
  apply le_antisymm
  · apply iSup_le
    intro z
    by_cases hz : z.val ∈ spectrum ℂ T
    · exact le_iSup (fun q : above T r => genEigenspace T.toLinearMap q.val ⊤) ⟨z.val,hz,z.property⟩
    · exact (no_root_off_spectrum hc (norm_pos_iff.mp (hr.trans z.property)) hz).trans bot_le
  · exact iSup_le fun z =>
      le_iSup (fun q : {z : ℂ // r < ‖z‖} => genEigenspace T.toLinearMap q.val ⊤)
        ⟨z.val,z.property.2⟩

theorem range_count {T : H →L[ℂ] H} (hc : IsCompactOperator T) {r : ℝ}
    (hr : 0 < r) (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) (hf : (above T r).Finite) :
    finrank ℂ (Contours.outer r T).toLinearMap.range =
      ∑ z ∈ hf.toFinset, finrank ℂ (genEigenspace T.toLinearMap z ⊤) := by
  classical
  let D := Contours.outer r T
  let s := hf.toFinset
  let : FiniteDimensional ℂ D.toLinearMap.range :=
    Annulus.finite_of_compact_projection (Contours.idempotent hr h) (Contours.compact hr h hc)
  have hs (z : s) : z.val ∈ above T r := by
    simpa only [s, Finite.mem_toFinset] using z.property
  have hm (z : above T r) : z.val ∈ s := by
    simpa only [s, Finite.mem_toFinset] using z.property
  let e : s → ℂ := Subtype.val
  let V (z : s) := genEigenspace T.toLinearMap (e z) ⊤
  let (z : s) : FiniteDimensional ℂ (V z) :=
    Submodule.finiteDimensional_of_le ((OperatorPrimalRiesz.root_sides hr h z.val).1 (hs z).2)
  have he : D.toLinearMap.range = ⨆ z : s, V z := by
    rw [show D.toLinearMap.range = _ from range_eq_above hc hr h]
    apply le_antisymm
    · exact iSup_le fun z => le_iSup V ⟨z.val,hm z⟩
    · exact iSup_le fun z => le_iSup (fun q : above T r => genEigenspace T.toLinearMap q.val ⊤)
        ⟨z.val,hs z⟩
  rw [show (Contours.outer r T).toLinearMap.range = _ from he]
  have heq := OperatorRootSums.generalized_sum T.toLinearMap e Subtype.val_injective
  change finrank ℂ ↥(⨆ z : s, V z) = _
  rw [show finrank ℂ ↥(⨆ z : s, V z) = ∑ z : s, finrank ℂ (V z) from heq]
  exact Finset.sum_coe_sort s (fun z => finrank ℂ (genEigenspace T.toLinearMap z ⊤))

theorem eigenspace_count {T B : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hB : Tendsto (fun n : ℕ => PowerRoot.Ck (n+1) T) atTop (𝓝 B))
    {d : ℝ} (hd : 0 < d) (hf : (onRadius T d).Finite) :
    finrank ℂ (eigenspace B.toLinearMap (d : ℂ)) =
      ∑ z ∈ hf.toFinset, finrank ℂ (genEigenspace T.toLinearMap z ⊤) := by
  classical
  obtain ⟨a,c,ha,had,hdc,hra,hrc,hi,hdim⟩ := OperatorCutRank.isolated_cut_rank hc hB hd
  let hfa := above_finite hc ha
  let hfc := above_finite hc (hd.trans hdc)
  rw [range_count hc ha hra hfa, range_count hc (hd.trans hdc) hrc hfc,
    sum_band had hdc hi hfa hfc hf] at hdim
  exact (Nat.add_left_cancel hdim).symm

#print axioms range_eq_above
#print axioms range_count
#print axioms eigenspace_count
end HilbertPolya.Spectral.OperatorLimitMultiplicity