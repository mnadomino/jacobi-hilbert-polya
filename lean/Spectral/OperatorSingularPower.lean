import Spectral.OperatorApproximation
import Spectral.OperatorPowerRoot

/-! The singular-value power identity on finite-dimensional Hilbert spaces. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorSingularPower

open OperatorApproximation Finset InnerProductSpace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A lower norm bound on an `(i+1)`-dimensional subspace forces the
corresponding lower bound on the zero-based approximation number. -/
theorem singular_ge_of_subspace (B : E →L[ℂ] E) (W : Submodule ℂ E)
    {i : ℕ} (hd : i < Module.finrank ℂ W) {c : ℝ}
    (hlow : ∀ x ∈ W, c * ‖x‖ ≤ ‖B x‖) : c ≤ singular B i := by
  by_contra! h
  obtain ⟨A, hA, herr⟩ := exists_approx B i (sub_pos.mpr h)
  let L : W →ₗ[ℂ] A.range :=
    (A.toLinearMap.domRestrict W).codRestrict A.range (fun x => ⟨x.val, rfl⟩)
  let _ : FiniteDimensional ℂ A.range :=
    Module.rank_lt_aleph0_iff.mp (hA.trans_lt (Cardinal.natCast_lt_aleph0))
  have ha : Module.finrank ℂ A.range ≤ i := by
    exact_mod_cast (show (Module.finrank ℂ A.range : Cardinal) ≤ (i : Cardinal) by
      rw [Module.finrank_eq_rank]
      exact hA)
  have hn : ¬ Function.Injective L := fun hi =>
    (not_lt_of_ge ((LinearMap.finrank_le_finrank_of_injective hi).trans ha)) hd
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hn
  let z := x.val - y.val
  have hz : z ≠ 0 := fun e => hne (Subtype.ext (sub_eq_zero.mp e))
  have hzA : A z = 0 := by
    change A (x.val - y.val) = 0
    rw [map_sub, show A x.val = A y.val from congrArg Subtype.val hxy, sub_self]
  have hup := (B-A).le_opNorm z
  rw [show (B-A) z = B z - A z from rfl, hzA, sub_zero] at hup
  exact (not_lt_of_ge ((hlow z (W.sub_mem x.prop y.prop)).trans hup))
    (mul_lt_mul_of_pos_right (by linarith only [herr]) (norm_pos_iff.mpr hz))

private def head {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (p : ℕ) (hp : p ≤ n) : Fin p → E :=
  fun j => b ⟨j, j.isLt.trans_le hp⟩

private theorem head_orthonormal {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    {p : ℕ} (hp : p ≤ n) : Orthonormal ℂ (head b p hp) :=
  b.orthonormal.comp (fun j : Fin p => (⟨j.val,j.isLt.trans_le hp⟩ : Fin n))
    (fun _ _ e => Fin.ext (congrArg (fun j : Fin n => j.val) e))

private theorem head_inner_zero {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    {p : ℕ} (hp : p ≤ n) {x : E} (hx : x ∈ Submodule.span ℂ (Set.range (head b p hp)))
    (j : Fin n) (hj : p ≤ j.val) : inner ℂ (b j) x = 0 := by
  refine Submodule.span_induction (p := fun x _ => inner ℂ (b j) x = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact b.orthonormal.inner_eq_zero (fun e => by
      have := congrArg Fin.val e
      exact (not_lt_of_ge hj) (this ▸ i.isLt))
  · exact inner_zero_right _
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_right, hx, mul_zero]

/-- Exact finite minimax for a decreasing diagonal squared-energy profile. -/
theorem singular_eq_sqrt_of_profile {n : ℕ} (B : E →L[ℂ] E)
    (b : OrthonormalBasis (Fin n) ℂ E) (μ : Fin n → ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hdec : Antitone μ)
    (hprofile : ∀ x, ‖B x‖^2 = ∑ j, μ j * ‖inner ℂ (b j) x‖^2)
    (i : Fin n) : singular B i = Real.sqrt (μ i) := by
  apply le_antisymm
  · let W := Submodule.span ℂ (Set.range (head b i.val i.isLt.le))
    let _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    let _ : CompleteSpace W := FiniteDimensional.complete ℂ W
    let A := B ∘L W.starProjection
    have hW : Module.finrank ℂ W = i := by
      simpa using finrank_span_eq_card (head_orthonormal b i.isLt.le).linearIndependent
    have hA : rank A ≤ (i.val : Cardinal) := by
      change (B.toLinearMap.comp W.starProjection.toLinearMap).rank ≤ _
      apply (LinearMap.rank_comp_le_right _ _).trans
      change Module.rank ℂ W.starProjection.range ≤ _
      rw [W.range_starProjection, ← Module.finrank_eq_rank, hW]
    refine (singular_le_error B A hA).trans ?_
    apply (B-A).opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    let q := x - W.starProjection x
    have hq : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
    have hqnorm : ‖q‖ ≤ ‖x‖ := by
      change ‖x - W.starProjection x‖ ≤ ‖x‖
      rw [← W.starProjection_orthogonal_val]
      exact Wᗮ.norm_starProjection_apply_le x
    have hbound : ‖B q‖ ≤ Real.sqrt (μ i) * ‖q‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hprofile, mul_pow, Real.sq_sqrt (hμ i), ← b.sum_sq_norm_inner_right q, mul_sum]
      apply sum_le_sum
      intro j _
      by_cases hj : i ≤ j
      · exact mul_le_mul_of_nonneg_right (hdec hj) (sq_nonneg _)
      · have hm : b j ∈ W := Submodule.subset_span ⟨⟨j.val, lt_of_not_ge hj⟩, rfl⟩
        rw [(W.mem_orthogonal q).mp hq _ hm]
        simp
    have he : (B-A) x = B q := by
      change B x - B (W.starProjection x) = B (x-W.starProjection x)
      rw [map_sub]
    rw [he]
    exact hbound.trans (mul_le_mul_of_nonneg_left hqnorm (Real.sqrt_nonneg _))
  · let W := Submodule.span ℂ (Set.range (head b (i.val+1) i.isLt))
    have hW : Module.finrank ℂ W = i.val+1 := by
      simpa using finrank_span_eq_card (head_orthonormal b i.isLt).linearIndependent
    apply singular_ge_of_subspace B W (by rw [hW]; omega)
    intro x hx
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt (hμ i), ← b.sum_sq_norm_inner_right x, mul_sum, hprofile]
    apply sum_le_sum
    intro j _
    by_cases hj : j ≤ i
    · exact mul_le_mul_of_nonneg_right (hdec hj) (sq_nonneg _)
    · rw [head_inner_zero b i.isLt hx j (by change ¬ j.val ≤ i.val at hj; omega)]
      simp

private theorem profile_of_eigenbasis [CompleteSpace E] {n : ℕ} {A : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (b : OrthonormalBasis (Fin n) ℂ E) (evals : Fin n → ℝ)
    (hn : ∀ j, 0 ≤ evals j) (he : ∀ j, A (b j) = (evals j : ℂ) • b j) (x : E) :
    ‖A x‖^2 = ∑ j, (evals j)^2 * ‖inner ℂ (b j) x‖^2 := by
  rw [← b.sum_sq_norm_inner_right (A x)]
  apply sum_congr rfl
  intro j _
  have hstar : A.adjoint = A := hA.star_eq
  rw [← adjoint_inner_left, hstar, he, inner_smul_left]
  change ‖(starRingEnd ℂ) (evals j : ℂ) * _‖^2 = _
  rw [Complex.conj_ofReal, norm_mul, Complex.norm_of_nonneg (hn j), mul_pow]

private theorem pow_apply_eigenvector {A : E →L[ℂ] E} {x : E} {a : ℂ}
    (he : A x = a • x) (k : ℕ) : (A^k) x = a^k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]

/-- The normalized iterative-power identity for all approximation numbers,
including the zero padding beyond the dimension. -/
theorem singular_Ck_pow_finite [CompleteSpace E] [FiniteDimensional ℂ E] (T : E →L[ℂ] E)
    {k : ℕ} (hk : 0 < k) (i : ℕ) :
    singular (PowerRoot.Ck k T) i ^ k = singular (T^k) i := by
  let A := PowerRoot.Ck k T
  have hA : PowerRoot.Positive A := PowerRoot.Ck_positive k T
  let n := Module.finrank ℂ E
  let hsymm := hA.1.isSymmetric
  let b := hsymm.eigenvectorBasis (n := n) rfl
  let evals := hsymm.eigenvalues (n := n) rfl
  have hb (j : Fin n) : A (b j) = (evals j : ℂ) • b j :=
    hsymm.apply_eigenvectorBasis rfl j
  have hEval (j : Fin n) : 0 ≤ evals j := by
    have hp := hA.2 (b j)
    rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at hp
    simpa using hp
  have hdec : Antitone evals := hsymm.eigenvalues_antitone rfl
  change singular A i ^ k = singular (T^k) i
  by_cases hi : i < n
  · let j : Fin n := ⟨i, hi⟩
    have hfirst : singular A j = evals j := by
      rw [singular_eq_sqrt_of_profile A b (fun j => (evals j)^2) (fun j => sq_nonneg _)
        (fun a b hab => pow_le_pow_left₀ (hEval b) (hdec hab) _)
        (profile_of_eigenbasis hA.1 b evals hEval hb), Real.sqrt_sq (hEval j)]
    have hsecond : singular (T^k) j = (evals j)^k := by
      have he (l : Fin n) : (A^k) (b l) = (↑((evals l)^k) : ℂ) • b l := by
        rw [Complex.ofReal_pow]
        exact pow_apply_eigenvector (hb l) k
      have hprofile (x : E) :
          ‖(T^k) x‖^2 = ∑ l, ((evals l)^k)^2 * ‖inner ℂ (b l) x‖^2 := by
        rw [← PowerRoot.Ck_energy hk T x]
        exact profile_of_eigenbasis (hA.1.pow k) b (fun l => (evals l)^k)
          (fun l => pow_nonneg (hEval l) _) he x
      have hevalsPow (a : Fin n) : 0 ≤ (evals a)^k := pow_nonneg (hEval a) _
      have hdeck : Antitone (fun l => (evals l)^k) :=
        fun a b hab => pow_le_pow_left₀ (hEval b) (hdec hab) _
      rw [singular_eq_sqrt_of_profile (T^k) b (fun j => ((evals j)^k)^2)
        (fun j => sq_nonneg _) (fun a b hab => pow_le_pow_left₀ (hevalsPow b) (hdeck hab) _)
        hprofile, Real.sqrt_sq (hevalsPow j)]
    change singular A j ^ k = singular (T^k) j
    rw [hfirst, hsecond]
  · have hz (B : E →L[ℂ] E) : singular B i = 0 := by
      apply singular_eq_zero_of_rank B
      refine B.toLinearMap.rank_le_domain.trans ?_
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (le_of_not_gt hi)
    rw [hz A, hz (T^k), zero_pow (Nat.ne_of_gt hk)]

#print axioms singular_ge_of_subspace
#print axioms singular_eq_sqrt_of_profile
#check singular_Ck_pow_finite
#print axioms singular_Ck_pow_finite

end HilbertPolya.Spectral.Translation.OperatorSingularPower
