import Spectral.OperatorOuterLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace HilbertPolya.Spectral.Translation.OperatorQuotientLimit

open OperatorSection OperatorEven OperatorApproximation
open PowerRoot ContinuousLinearMap OperatorKernelInv Arithmetic

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

noncomputable def extendEven (X : EvenSpace →L[ℂ] EvenSpace) : E →L[ℂ] E :=
  J.toContinuousLinearMap ∘L X ∘L OperatorSection.D

private theorem adjoint_J : ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EvenSpace) (F := E) J.toContinuousLinearMap = OperatorSection.D := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right]
  exact adj y x

private theorem extendEven_mul (X Y : EvenSpace →L[ℂ] EvenSpace) :
    extendEven (X * Y) = extendEven X * extendEven Y := by
  apply ContinuousLinearMap.ext
  intro x
  change J (X (Y (OperatorSection.D x))) = J (X (OperatorSection.D (J (Y (OperatorSection.D x)))))
  rw [retract]

private theorem adjoint_sandwich {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (j : V →L[ℂ] W) (X : V →L[ℂ] V) (d : W →L[ℂ] V) :
    adjoint (j ∘L X ∘L d) = adjoint d ∘L adjoint X ∘L adjoint j := by
  simp only [adjoint_comp, comp_assoc]
private theorem extendEven_star (X : EvenSpace →L[ℂ] EvenSpace) :
    extendEven (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EvenSpace) (F := EvenSpace) X) =
      (extendEven X).adjoint := by
  have he : ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := EvenSpace) OperatorSection.D = J.toContinuousLinearMap := by rw [← adjoint_J, adjoint_adjoint]
  have h := adjoint_sandwich (V := EvenSpace) (W := E) J.toContinuousLinearMap X OperatorSection.D
  rw [adjoint_J, he] at h
  exact h.symm

private theorem extendEven_pow (X : EvenSpace →L[ℂ] EvenSpace) {k : ℕ} (hk : 0 < k) :
    extendEven (X ^ k) = extendEven X ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ X, pow_succ (extendEven X), extendEven_mul, ih (Nat.succ_pos _)]

theorem power_extendEven {k : ℕ} (hk : 0 < k) :
    Ck k B = extendEven (Ck (H := EvenSpace) k A) := by
  have hB : B = extendEven A := ContinuousLinearMap.ext split
  rw [hB]
  have hp := Ck_positive (H := EvenSpace) k A
  apply Ck_unique hk
  · constructor
    · change (extendEven (Ck (H := EvenSpace) k A)).adjoint = _
      rw [← extendEven_star]
      congr 1
      exact hp.1
    · intro x
      change 0 ≤ (⟪x, J (Ck (H := EvenSpace) k A (OperatorSection.D x))⟫_ℂ).re
      have h := adjoint_inner_left (𝕜 := ℂ) (E := EvenSpace) (F := E)
        J.toContinuousLinearMap (Ck (H := EvenSpace) k A (OperatorSection.D x)) x
      rw [adjoint_J] at h
      exact h ▸ hp.2 _
  · rw [← extendEven_pow _ (by positivity), Ck_pow hk, extendEven_mul, star_eq_adjoint, extendEven_star,
      extendEven_pow _ hk]
    rfl

set_option maxHeartbeats 800000 in
theorem quotient_outer_limit (S : ℕ → Submodule ℂ E) [∀ n, FiniteDimensional ℂ (S n)]
    (hl : ∀ x, Tendsto (fun n => (S n).starProjection x) atTop (𝓝 x)) :
    ∃ L : EvenSpace →L[ℂ] EvenSpace, Positive (H := EvenSpace) L ∧ IsCompactOperator L ∧
      Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n+1) A) atTop (𝓝 L) ∧
      Tendsto (fun p : ℕ × ℕ => traceSum
        (Ck p.2 (OperatorPowerLimits.compressed (S p.1)) - extendEven L))
        (Filter.comap (fun p : ℕ × ℕ => min p.1 p.2) atTop) (𝓝 0) := by
  obtain ⟨u,v,hu,hser⟩ := OperatorArithmetic.nuclear
  have ha := OperatorMeshTrace.compact_of_trace (H := EvenSpace) A (OperatorSections.trace_class (V := EvenSpace) hu hser)
  have hk : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  obtain ⟨L, hp, hc, href, _⟩ := OperatorPowerConvergence.norm_limit (H := EvenSpace) (U := fun _ : ℕ => A) ha tendsto_const_nhds
    (Eventually.of_forall fun _ : ℕ => ha) hk
  obtain ⟨M, _, _, hm, htr⟩ := OperatorOuterLimit.outer_limit S hl
  have hcont : Continuous extendEven := by unfold extendEven; fun_prop
  have ht := (hcont.tendsto L).comp href
  have he : M = extendEven L :=
    tendsto_nhds_unique hm (by simpa only [Function.comp_def, ← power_extendEven (Nat.succ_pos _)] using ht)
  exact ⟨L, hp, hc, href, he ▸ htr⟩

#print axioms power_extendEven
#print axioms quotient_outer_limit
end HilbertPolya.Spectral.Translation.OperatorQuotientLimit