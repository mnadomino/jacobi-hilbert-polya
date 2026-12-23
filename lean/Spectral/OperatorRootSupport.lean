import Spectral.OperatorAdjointRoot
import Spectral.OperatorLimitCut
import Spectral.OperatorCutRadii

set_option autoImplicit false

namespace HilbertPolya.Spectral.OperatorRootSupport

open Filter Metric spectrum Module End
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem support_of_ranges {T B : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hB : Tendsto (fun n : ℕ => PowerRoot.Ck (n + 1) T) atTop (𝓝 B))
    (hP : ∀ r : ℝ, 0 < r → sphere (0 : ℂ) r ⊆ resolventSet ℂ T →
      (Contours.outer r T).kerᗮ =
        ⨆ z : {z : ℂ // r < ‖z‖}, genEigenspace (star T).toLinearMap z.val ⊤) :
    B.kerᗮ =
      (⨆ z : {z : ℂ // z ≠ 0}, genEigenspace (star T).toLinearMap z.val ⊤).topologicalClosure := by
  let W := ⨆ z : {z : ℂ // z ≠ 0}, genEigenspace (star T).toLinearMap z.val ⊤
  have hk : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  suffices hw : B.ker = Wᗮ by
    rw [hw, Submodule.orthogonal_orthogonal_eq_closure]
  apply le_antisymm
  · rw [show Wᗮ = ⨅ z : {z : ℂ // z ≠ 0}, (genEigenspace (star T).toLinearMap z.val ⊤)ᗮ
      by exact (Submodule.iInf_orthogonal _).symm]
    apply le_iInf
    intro z x hx
    obtain ⟨r, hr, hres⟩ := OperatorCutRadii.exists_admissible T hc (norm_pos_iff.mpr z.property)
    let V := (Contours.outer r T).kerᗮ
    obtain ⟨_, b, _, _, hb, _, _, hhi⟩ :=
      OperatorLimitCut.split hc tendsto_const_nhds (Eventually.of_forall fun _ => hc) hk hB hr.1 hres
    have hl : b * ‖V.starProjection x‖ ≤ 0 := by simpa only [show B x = 0 from hx, norm_zero] using hhi x
    have hz0 : V.starProjection x = 0 := by
      by_contra hn
      exact (not_lt_of_ge hl) (mul_pos (hr.1.trans hb) (norm_pos_iff.mpr hn))
    have hle : genEigenspace (star T).toLinearMap z.val ⊤ ≤ V := by
      rw [show V = _ from hP r hr.1 hres]
      exact le_iSup (fun w : {w : ℂ // r < ‖w‖} => genEigenspace (star T).toLinearMap w.val ⊤)
        ⟨z.val,hr.2⟩
    exact Submodule.orthogonal_le hle (V.starProjection_apply_eq_zero_iff.mp hz0)
  · intro x hx
    change B x = 0
    by_contra hn
    have hnorm : 0 < ‖B x‖ := norm_pos_iff.mpr hn
    let ε : ℝ := ‖B x‖ / (‖x‖ + 1)
    have hε : 0 < ε := div_pos hnorm (by positivity)
    obtain ⟨r, hr, hres⟩ := OperatorCutRadii.exists_admissible T hc hε
    let V := (Contours.outer r T).kerᗮ
    have hle : V ≤ W := by
      rw [show V = _ from hP r hr.1 hres]
      apply iSup_le
      intro z
      have hz : z.val ≠ 0 := norm_pos_iff.mp (hr.1.trans z.property)
      exact le_iSup (fun w : {w : ℂ // w ≠ 0} => genEigenspace (star T).toLinearMap w.val ⊤)
        ⟨z.val,hz⟩
    have hz0 := V.starProjection_apply_eq_zero_iff.mpr (Submodule.orthogonal_le hle hx)
    obtain ⟨a, _, ha, har, _, _, hlo, _⟩ :=
      OperatorLimitCut.split hc tendsto_const_nhds (Eventually.of_forall fun _ => hc) hk hB hr.1 hres
    have hlt : a * (‖x‖ + 1) < ‖B x‖ :=
      (lt_div_iff₀ (by positivity)).mp (har.trans hr.2)
    exact (not_lt_of_ge (hlo x hz0)) ((lt_add_of_pos_right _ ha).trans
      (by simpa only [mul_add, mul_one] using hlt))

#print axioms support_of_ranges
end HilbertPolya.Spectral.OperatorRootSupport