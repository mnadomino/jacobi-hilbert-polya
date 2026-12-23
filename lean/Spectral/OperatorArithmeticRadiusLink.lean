import Spectral.OperatorArithmeticMultiplicity
import Spectral.OperatorArithmeticTransversal

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Module End
open scoped Topology BigOperators

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticRadiusLink

open OperatorEven OperatorKernelInv OperatorInvert Arithmetic PowerRoot
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

private theorem eigenvalue_of_dim_pos {H : Type*} [AddCommGroup H] [Module ℂ H]
    (V : Module.End ℂ H) (z : ℂ) (h : 0 < finrank ℂ (eigenspace V z)) :
    HasEigenvalue V z := by
  rw [hasEigenvalue_iff]
  intro hz
  rw [hz, finrank_bot] at h
  exact (lt_irrefl 0) h

theorem spectrum_iff {B : EvenSpace →L[ℂ] EvenSpace}
    (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))
    {b : ℝ} (hb : 0 < b) :
    (b : ℂ) ∈ spectrum ℂ B ↔ ∃ s ∈ XiZeros, b = (‖s‖ ^ 2)⁻¹ := by
  constructor
  · intro he
    have he' : HasEigenvalue B.toLinearMap (b : ℂ) :=
      (IsCompactOperator.hasEigenvalue_iff_mem_spectrum (T := B) hc
        (Complex.ofReal_ne_zero.mpr hb.ne')).mpr he
    have hmod : ∃ μ ∈ spectrum ℂ A, ‖μ‖ = b := by
      refine OperatorSpectralJump.eigenvalue_has_modulus (H := EvenSpace) (T := A) (B := B)
        ?_ ?_ hb ?_
      · exact OperatorArithmetic.compact
      · exact hB
      · exact he'
    obtain ⟨μ, hμ, hnorm⟩ := hmod
    have hne : μ ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hb)
    obtain ⟨s, hs, rfl⟩ := (OperatorArithmetic.spectrum_iff hne).mp hμ
    exact ⟨s, hs, hnorm.symm.trans (by rw [inverseValue, norm_mul, norm_inv, ← inv_pow, pow_two])⟩
  · rintro ⟨s, hs, he⟩
    have hr : 0 < ‖s‖ := by
      apply norm_pos_iff.mpr
      intro h
      have hnorm := congrArg norm h
      rw [norm_zero] at hnorm
      rw [he, hnorm] at hb
      norm_num at hb
    obtain ⟨P, h1, h2, h3⟩ := OperatorArithmeticTransversal.exists_transversal ‖s‖
    obtain ⟨t, ht, _⟩ := h2 s hs rfl
    have hsum : 0 < ∑ u ∈ P, XiOrder u :=
      (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).2
        ⟨t, ht, XiZeros_orders t (h1 t ht).1⟩
    have hd := OperatorArithmeticMultiplicity.eigenspace_finrank hB hr P h1 h2 h3
    rw [← hd, ← he] at hsum
    rw [ContinuousLinearMap.spectrum_eq]
    exact (eigenvalue_of_dim_pos B.toLinearMap (b : ℂ) hsum).mem_spectrum

#print axioms spectrum_iff

end HilbertPolya.Spectral.Translation.OperatorArithmeticRadiusLink