import Spectral.OperatorLimitMultiplicity
import Spectral.OperatorArithmeticSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Module End
open scoped Topology BigOperators ComplexConjugate

namespace HilbertPolya.Spectral.Translation.OperatorArithmeticMultiplicity

open OperatorEven OperatorKernelInv OperatorInvert Arithmetic PowerRoot OperatorBandCount
local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

/-- The primal root space at the inverse square of a zero has dimension its order. -/
theorem root_order {s : ℂ} (hs : s ∈ XiZeros) :
    finrank ℂ (genEigenspace A.toLinearMap (inverseValue s) ⊤) = XiOrder s := by
  obtain ⟨h1,h2,_⟩ := OperatorArithmetic.block hs
  let V := genEigenspace A.toLinearMap (inverseValue s) ⊤
  have hh (x : EvenSpace) : x ∈ V ↔ ∃ n : ℕ,
      (OperatorArithmetic.offset A (inverseValue s) ^ n) x = 0 :=
    mem_genEigenspace_top
  let f : V →ₗ[ℂ] pairedEven s :=
    { toFun := fun x => ⟨x.val.val, (h1 x.val).mp ((hh x.val).mp x.property)⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h : x.val.val = y.val.val := congrArg (fun z : pairedEven s => z.val) hxy
      exact Subtype.ext (Subtype.ext h)
    · intro y
      have hy : y.val ∈ evenPart Theta.reflect_K := y.property.2
      let z : EvenSpace := ⟨y.val,hy⟩
      exact ⟨⟨z, (hh z).mpr ((h1 z).mpr y.property)⟩, Subtype.ext rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans h2

private theorem value_norm (s : ℂ) : ‖inverseValue s‖ = (‖s‖^2)⁻¹ := by
  simp [inverseValue, sq]

private theorem value_pair {s t : ℂ} (h : inverseValue s = inverseValue t) :
    t = s ∨ t = -s := by
  have h' : (t⁻¹-s⁻¹) * (t⁻¹+s⁻¹) = 0 := by
    have he : t⁻¹*t⁻¹ = s⁻¹*s⁻¹ := h.symm
    linear_combination he
  rcases mul_eq_zero.mp h' with h₁ | h₂
  · exact Or.inl (inv_injective (sub_eq_zero.mp h₁))
  · right
    apply inv_injective
    rw [inv_neg]
    exact eq_neg_of_add_eq_zero_left h₂

/-- Count one representative of each opposite pair of Xi zeros at a fixed radius. -/
theorem eigenspace_finrank {B : EvenSpace →L[ℂ] EvenSpace}
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 B))
    {r : ℝ} (hr : 0 < r) (Pr : Finset ℂ)
    (h1 : ∀ s ∈ Pr, s ∈ XiZeros ∧ ‖s‖ = r)
    (h2 : ∀ s ∈ XiZeros, ‖s‖ = r → ∃ t ∈ Pr, t = s ∨ t = -s)
    (h3 : ∀ s ∈ Pr, ∀ t ∈ Pr, t = s ∨ t = -s → t = s) :
    finrank ℂ (eigenspace B.toLinearMap (((r^2)⁻¹ : ℝ) : ℂ)) = ∑ s ∈ Pr, XiOrder s := by
  classical
  let d : ℝ := (r^2)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  let hf := onRadius_finite (H := EvenSpace) OperatorArithmetic.compact hd
  have heq : hf.toFinset = Pr.image inverseValue := by
    ext μ
    rw [Finset.mem_image]
    constructor
    · intro hm
      have hm' : μ ∈ onRadius (H := EvenSpace) A d := by
        simpa only [Set.Finite.mem_toFinset] using hm
      have hμ : μ ≠ 0 := norm_pos_iff.mp (hm'.2.symm ▸ hd)
      obtain ⟨s,hs,heq⟩ := (OperatorArithmetic.spectrum_iff hμ).mp hm'.1
      have hnr : ‖s‖ = r := by
        have hh : (‖s‖^2)⁻¹ = (r^2)⁻¹ := (value_norm s).symm.trans
          ((congrArg (fun z : ℂ => ‖z‖) heq).trans hm'.2)
        have hk := inv_injective hh
        nlinarith [norm_nonneg s]
      obtain ⟨t,ht,h⟩ := h2 s hs hnr
      refine ⟨t,ht,?_⟩
      rcases h with rfl | rfl
      · exact heq
      · simpa [inverseValue] using heq
    · rintro ⟨s,hs,rfl⟩
      have hm : ‖inverseValue s‖ = d := (value_norm s).trans (by rw [(h1 s hs).2])
      have hμ : inverseValue s ≠ 0 := norm_pos_iff.mp (hm.symm ▸ hd)
      have hx : inverseValue s ∈ onRadius (H := EvenSpace) A d :=
        ⟨(OperatorArithmetic.spectrum_iff hμ).mpr ⟨s,(h1 s hs).1,rfl⟩,hm⟩
      simpa only [Set.Finite.mem_toFinset] using hx
  have he := OperatorLimitMultiplicity.eigenspace_count (H := EvenSpace)
    OperatorArithmetic.compact hB hd hf
  change finrank ℂ (eigenspace B.toLinearMap (d : ℂ)) = _
  rw [he, heq, Finset.sum_image]
  · exact Finset.sum_congr rfl fun s hs => root_order (h1 s hs).1
  · intro s hs t ht he
    exact (h3 s hs t ht (value_pair he)).symm

#print axioms root_order
#print axioms eigenspace_finrank
end HilbertPolya.Spectral.Translation.OperatorArithmeticMultiplicity