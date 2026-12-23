import Spectral.OperatorLimitCut
import Spectral.OperatorCutRadii

set_option autoImplicit false
open Filter Metric spectrum ContinuousLinearMap Module End
open scoped Topology

namespace HilbertPolya.Spectral.OperatorSpectralJump

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open PowerRoot OperatorGramCut

theorem eigenvalue_has_modulus {T B : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hB : Tendsto (fun n : ℕ => Ck (n+1) T) atTop (𝓝 B))
    {d : ℝ} (hd : 0 < d) (he : HasEigenvalue B.toLinearMap (d : ℂ)) :
    ∃ z ∈ spectrum ℂ T, ‖z‖ = d := by
  classical
  by_contra! hno
  have hres : sphere (0 : ℂ) d ⊆ resolventSet ℂ T := by
    intro z hz
    by_contra hh
    exact hno z hh (mem_sphere_zero_iff_norm.mp hz)
  have hk : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  let P := (Contours.outer d T).kerᗮ.starProjection
  obtain ⟨a,b,_,har,hrb,hcomm,hlo,hhi⟩ :=
    OperatorLimitCut.split hc tendsto_const_nhds (Eventually.of_forall fun _ => hc) hk hB hd hres
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  have hxe := hx.apply_eq_smul
  change B x = (d : ℂ) • x at hxe
  have hpx : B (P x) = (d : ℂ) • P x := by
    calc
      B (P x) = P (B x) := DFunLike.congr_fun hcomm.eq x
      _ = _ := by rw [hxe, map_smul]
  have hP : P (P x) = P x :=
    DFunLike.congr_fun (Contours.outer d T).kerᗮ.isIdempotentElem_starProjection x
  have hz : P x = 0 := by
    by_contra hz
    have hh := hhi (P x)
    change b * ‖P (P x)‖ ≤ ‖B (P x)‖ at hh
    rw [hP, hpx, norm_smul, Complex.norm_of_nonneg hd.le] at hh
    exact hrb.not_ge (le_of_mul_le_mul_right hh (norm_pos_iff.mpr hz))
  have hsmall := hlo x hz
  rw [hxe, norm_smul, Complex.norm_of_nonneg hd.le] at hsmall
  exact har.not_ge (le_of_mul_le_mul_right hsmall (norm_pos_iff.mpr hx.2))

private theorem positive_cut_eigen {Q : H →L[ℂ] H} (hp : Positive Q) {s : ℝ}
    (hs : 0 ≤ s) {z : ℂ} {x : H} (hx : Q x = z • x) :
    (rightSpace Q s).starProjection x = if s < z.re then x else 0 := by
  have he : Ck 1 Q = Q := Ck_unique (by decide) Q hp (by simp [hp.1.star_eq, pow_two])
  simpa only [pow_one] using rightCut_complex_eigen (k := 1) (S := Q) (by decide) hs (he.symm ▸ hx)

theorem cut_difference {B : H →L[ℂ] H} (hc : IsCompactOperator B) (hp : Positive B)
    {a d c : ℝ} (ha : 0 ≤ a) (had : a < d) (hdc : d ≤ c)
    (hisol : ∀ z : ℂ, HasEigenvalue B.toLinearMap z → a < z.re → z.re ≤ c → z = (d : ℂ)) :
    (rightSpace B a).starProjection - (rightSpace B c).starProjection =
      (eigenspace B.toLinearMap (d : ℂ)).starProjection := by
  classical
  let P := (rightSpace B a).starProjection - (rightSpace B c).starProjection
  let V := eigenspace B.toLinearMap (d : ℂ)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply OperatorEigenNorm.norm_le B _ hc hp.1 le_rfl (fun _ => 0)
  · simp
  · intro z x hx
    change (P - V.starProjection) x = 0 • x
    have hxe : B x = z • x := mem_eigenspace_iff.mp hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hZ := hasEigenvalue_of_hasEigenvector ⟨hx,hx0⟩
    have hpV : V.starProjection x = if z = (d : ℂ) then x else 0 := by
      split_ifs with h
      · apply V.starProjection_eq_self_iff.mpr
        change x ∈ eigenspace B.toLinearMap (d : ℂ)
        rwa [← h]
      · apply V.starProjection_apply_eq_zero_iff.mpr
        intro y hy
        exact hp.1.isSymmetric.orthogonalFamily_eigenspaces (Ne.symm h) ⟨y, hy⟩ ⟨x,hx⟩
    simp only [P, sub_apply, zero_smul, positive_cut_eigen hp ha hxe,
      positive_cut_eigen hp (ha.trans (had.le.trans hdc)) hxe, hpV]
    by_cases h : z = (d : ℂ)
    · rw [h]
      simp [had, not_lt_of_ge hdc]
    · have hn : ¬ (a < z.re ∧ z.re ≤ c) := fun hz => h (hisol z hZ hz.1 hz.2)
      by_cases hc' : c < z.re
      · simp [hc', (had.le.trans hdc).trans_lt hc', h]
      · have ha' : ¬ a < z.re := fun ht => hn ⟨ht, le_of_not_gt hc'⟩
        simp [ha', hc', h]

#print axioms eigenvalue_has_modulus
#print axioms cut_difference

/-- The cut below an isolated eigenvalue is an orthogonal sum of its
eigenspace and the cut above it. -/
theorem cut_sum {B : H →L[ℂ] H} (hc : IsCompactOperator B) (hp : Positive B)
    {a d c : ℝ} (ha : 0 ≤ a) (had : a < d) (hdc : d ≤ c)
    (hisol : ∀ z : ℂ, HasEigenvalue B.toLinearMap z → a < z.re → z.re ≤ c → z = (d : ℂ)) :
    let W := eigenspace B.toLinearMap (d : ℂ)
    rightSpace B a = rightSpace B c ⊔ W ∧ Disjoint (rightSpace B c) W := by
  let U := rightSpace B a
  let V := rightSpace B c
  let W := eigenspace B.toLinearMap (d : ℂ)
  have he := cut_difference hc hp ha had hdc hisol
  have hsum (x : H) : U.starProjection x = V.starProjection x + W.starProjection x := by
    have h := DFunLike.congr_fun he x
    exact sub_eq_iff_eq_add'.mp h
  have hWV : W ≤ Vᗮ := by
    intro x hx
    apply V.starProjection_apply_eq_zero_iff.mp
    change (rightSpace B c).starProjection x = 0
    rw [positive_cut_eigen hp (ha.trans (had.le.trans hdc)) (mem_eigenspace_iff.mp hx)]
    simp [not_lt_of_ge hdc]
  have hVW : V ≤ Wᗮ := V.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le hWV)
  refine ⟨le_antisymm ?_ (sup_le ?_ ?_), (Submodule.orthogonal_disjoint V).mono_right hWV⟩
  · intro x hx
    rw [← U.starProjection_eq_self_iff.mpr hx, hsum]
    exact Submodule.add_mem_sup (V.starProjection_apply_mem x) (W.starProjection_apply_mem x)
  · intro x hx
    apply U.starProjection_eq_self_iff.mp
    rw [hsum, V.starProjection_eq_self_iff.mpr hx,
      W.starProjection_apply_eq_zero_iff.mpr (hVW hx), add_zero]
  · intro x hx
    apply U.starProjection_eq_self_iff.mp
    rw [hsum, V.starProjection_apply_eq_zero_iff.mpr (hWV hx),
      W.starProjection_eq_self_iff.mpr hx, zero_add]

theorem cut_finrank {B : H →L[ℂ] H} (hc : IsCompactOperator B) (hp : Positive B)
    {a d c : ℝ} (ha : 0 ≤ a) (had : a < d) (hdc : d ≤ c)
    (hisol : ∀ z : ℂ, HasEigenvalue B.toLinearMap z → a < z.re → z.re ≤ c → z = (d : ℂ))
    [FiniteDimensional ℂ (rightSpace B a)] :
    finrank ℂ (rightSpace B a) =
      finrank ℂ (rightSpace B c) + finrank ℂ (eigenspace B.toLinearMap (d : ℂ)) := by
  obtain ⟨heq, hdis⟩ := cut_sum hc hp ha had hdc hisol
  let : FiniteDimensional ℂ (rightSpace B c) :=
    Submodule.finiteDimensional_of_le (le_sup_left.trans heq.ge)
  let : FiniteDimensional ℂ (eigenspace B.toLinearMap (d : ℂ)) :=
    Submodule.finiteDimensional_of_le (le_sup_right.trans heq.ge)
  rw [heq]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (rightSpace B c) (eigenspace B.toLinearMap (d : ℂ))
  rw [hdis.eq_bot, finrank_bot, add_zero] at hh
  exact hh

#print axioms cut_sum
#print axioms cut_finrank
end HilbertPolya.Spectral.OperatorSpectralJump