import Spectral.OperatorRieszLimit

open ContinuousLinearMap Submodule
open Filter Metric Set
open spectrum
open scoped Topology

namespace HilbertPolya.Spectral.OperatorCutGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem cross_norm (U V : Submodule ℂ H) [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] :
    ‖U.starProjection * V.starProjection‖ = ‖V.starProjection * U.starProjection‖ := by
  calc
    _ = ‖star (U.starProjection * V.starProjection)‖ := (norm_star _).symm
    _ = _ := by rw [star_mul, (isSelfAdjoint_starProjection V).star_eq,
      (isSelfAdjoint_starProjection U).star_eq]

/-- Equal finite dimension and one small cross term control the gap in projection norm. -/
theorem gap (U V : Submodule ℂ H) [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (hd : Module.finrank ℂ U = Module.finrank ℂ V)
    {e : ℝ} (he : 0 ≤ e) (he1 : e < 1)
    (h : ∀ x ∈ Vᗮ, ‖U.starProjection x‖ ≤ e * ‖x‖) :
    ‖U.starProjection - V.starProjection‖ ≤ e + e / (1 - e) := by
  have h₁ : ‖U.starProjection * Vᗮ.starProjection‖ ≤ e := by
    apply opNorm_le_bound _ he
    intro x
    exact (h _ (starProjection_apply_mem _ _)).trans
      (mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le x) he)
  have h₂ : ‖Vᗮ.starProjection * U.starProjection‖ ≤ e :=
    (cross_norm _ _).le.trans h₁
  have hu (x : H) (hx : x ∈ U) : ‖Vᗮ.starProjection x‖ ≤ e * ‖x‖ := by
    simpa [mul_apply_eq_comp, U.starProjection_eq_self_iff.mpr hx] using
      (le_opNorm (Vᗮ.starProjection * U.starProjection) x).trans
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg x))
  have lower (x : H) (hx : x ∈ U) : (1 - e) * ‖x‖ ≤ ‖V.starProjection x‖ := by
    have htri : ‖x‖ ≤ ‖V.starProjection x‖ + ‖Vᗮ.starProjection x‖ := by
      simpa only [V.starProjection_add_starProjection_orthogonal] using
        norm_add_le (V.starProjection x) (Vᗮ.starProjection x)
    linarith [hu x hx]
  let f : U →ₗ[ℂ] V := V.orthogonalProjectionOnto.toLinearMap.comp U.subtype
  have hs : Function.Surjective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have hzero : V.starProjection (x : H) = 0 := congrArg Subtype.val hx
    have hl := lower x x.property
    rw [hzero, norm_zero] at hl
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hl (sub_pos.mpr he1)) (norm_nonneg _)))
  have h₃ : ‖Uᗮ.starProjection * V.starProjection‖ ≤ e / (1 - e) := by
    apply opNorm_le_bound _ (div_nonneg he (sub_nonneg.mpr he1.le))
    intro y
    obtain ⟨x, hx⟩ := hs (V.orthogonalProjectionOnto y)
    have hxy : V.starProjection (x : H) = V.starProjection y := congrArg Subtype.val hx
    have hz : Uᗮ.starProjection (x : H) = 0 :=
      U.starProjection_orthogonal_apply_eq_zero x.property
    change ‖Uᗮ.starProjection (V.starProjection y)‖ ≤ _
    rw [← hxy, eq_sub_of_add_eq (V.starProjection_add_starProjection_orthogonal (x : H)),
      map_sub, hz, zero_sub, norm_neg]
    have hl : ‖(x : H)‖ ≤ ‖y‖ / (1 - e) := by
      rw [le_div_iff₀ (sub_pos.mpr he1), mul_comm]
      exact (lower x x.property).trans (by rw [hxy]; exact V.norm_starProjection_apply_le y)
    exact (Uᗮ.norm_starProjection_apply_le _).trans ((hu x x.property).trans
      (by convert mul_le_mul_of_nonneg_left hl he using 1; ring))
  have hid (W : Submodule ℂ H) [W.HasOrthogonalProjection] :
      Wᗮ.starProjection = 1 - W.starProjection := by
    rw [eq_sub_iff_add_eq, add_comm, ← W.id_eq_sum_starProjection_self_orthogonalComplement]
    rfl
  rw [show U.starProjection - V.starProjection =
      U.starProjection * Vᗮ.starProjection - Uᗮ.starProjection * V.starProjection by
    simp only [hid, mul_sub, sub_mul, mul_one, one_mul]
    abel]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₃)

/-- The small cross term for the kernels of two idempotents. -/
private theorem kernel_cross (D E : H →L[ℂ] H) (hE : E * E = E) :
    ‖E.kerᗮ.starProjection * D.ker.starProjection‖ ≤ ‖D - E‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro y
  let x := D.ker.starProjection y
  have hx : D x = 0 := by
    change x ∈ D.ker
    exact starProjection_apply_mem _ _
  have hm : x - E x ∈ E.ker := by
    change E (x - E x) = 0
    rw [map_sub, show E (E x) = E x from DFunLike.congr_fun hE x, sub_self]
  have hz : E.kerᗮ.starProjection (x - E x) = 0 :=
    E.ker.starProjection_orthogonal_apply_eq_zero hm
  change ‖E.kerᗮ.starProjection x‖ ≤ ‖D - E‖ * ‖y‖
  have heq : E.kerᗮ.starProjection x = -(E.kerᗮ.starProjection ((D - E) x)) := by
    rw [sub_apply, hx, zero_sub, map_neg, neg_neg]
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
  rw [heq, norm_neg]
  exact (E.kerᗮ.norm_starProjection_apply_le _).trans ((le_opNorm (D - E) x).trans
    (mul_le_mul_of_nonneg_left (D.ker.norm_starProjection_apply_le y) (norm_nonneg _)))

/-- Convergence of idempotents controls convergence of their orthogonal kernel cuts. -/
theorem kernel_gap (D E : H →L[ℂ] H) (hD : D * D = D) (hE : E * E = E) :
    ‖D.kerᗮ.starProjection - E.kerᗮ.starProjection‖ ≤ 2 * ‖D - E‖ := by
  have hid (W : Submodule ℂ H) [W.HasOrthogonalProjection] :
      W.starProjection = 1 - Wᗮ.starProjection := by
    rw [eq_sub_iff_add_eq, ← W.id_eq_sum_starProjection_self_orthogonalComplement]
    rfl
  have heq : D.kerᗮ.starProjection - E.kerᗮ.starProjection =
      D.ker.starProjection * (-E.kerᗮ.starProjection) +
        D.kerᗮ.starProjection * E.ker.starProjection := by
    nth_rw 1 [hid D.ker, hid E.ker]
    simp only [mul_neg, sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [heq]
  have hn : ‖D.ker.starProjection * (-E.kerᗮ.starProjection)‖ ≤ ‖D - E‖ := by
    rw [mul_neg, norm_neg, cross_norm]
    exact kernel_cross D E hE
  have hm : ‖D.kerᗮ.starProjection * E.ker.starProjection‖ ≤ ‖D - E‖ := by
    simpa only [norm_sub_rev E D] using kernel_cross E D hD
  exact (norm_add_le _ _).trans (by linarith)

private noncomputable def kerOrthogonalEquiv (D : H →L[ℂ] H) :
    ↥D.kerᗮ ≃ₗ[ℂ] ↥D.toLinearMap.range :=
  D.toLinearMap.kerComplementEquivRange D.ker.isCompl_orthogonal.symm

/-- Joint projection convergence once the actual norm cuts have been supplied. -/
theorem cut_tendsto {T : H →L[ℂ] H} {r : ℝ} (hc : IsCompactOperator T) (hr : 0 < r)
    (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T)
    {ι : Type*} {l : Filter ι} {U : ι → H →L[ℂ] H} (hU : Tendsto U l (𝓝 T))
    {k : ι → ℕ} (hk : Tendsto k l atTop)
    {J : ι → Submodule ℂ H} [∀ n, (J n).HasOrthogonalProjection]
    (hJ : ∀ᶠ n in l,
      Contours.Cut (U n ^ k n) (J n).starProjection (r ^ k n)) :
    Tendsto (fun n => (J n).starProjection) l
      (𝓝 (Contours.outer r T).kerᗮ.starProjection) := by
  let D := Contours.outer r T
  let E n := Contours.outer r (U n)
  have hE : Tendsto E l (𝓝 D) := Annulus.outside_limit hr h hU
  have hIdD : D * D = D := Contours.idempotent hr h
  have hIdE : ∀ᶠ n in l, E n * E n = E n := by
    obtain ⟨_, _, _, _, _, _, _, hn⟩ := Contours.nearby hr h
    filter_upwards [hU.eventually hn] with n hn
    exact hn.1.project hn.2.1 hn.2.2
  let : FiniteDimensional ℂ (Annulus.ran D) :=
    Annulus.finite_of_compact_projection hIdD (Contours.compact hr h hc)
  have hRank := Annulus.rank_stable hIdD hE hIdE
  obtain ⟨e, N, he, hcomp⟩ := Contours.comparison hr h
  let f (n : ι) : ℝ := |e (k n)|
  have hf : Tendsto f l (𝓝 0) := by simpa [f] using (he.comp hk).abs
  have hsmall : ∀ᶠ n in l, f n < 1 := hf.eventually (gt_mem_nhds one_pos)
  have hbound : ∀ᶠ n in l,
      ‖(J n).starProjection - D.kerᗮ.starProjection‖ ≤
        f n + f n / (1 - f n) + 2 * ‖E n - D‖ := by
    filter_upwards [hRank, hIdE, hsmall, hJ, hk.eventually (eventually_ge_atTop N),
      hU.eventually hcomp] with n hn hId hf1 hj hkn hp
    obtain ⟨hcross, hrank⟩ := hp (k n) hkn _ hj
    obtain ⟨hd, heq⟩ := hrank hn.1
    have heqJ : (J n).starProjection.toLinearMap.range = J n := (J n).range_starProjection
    rw [heqJ] at hd heq
    let : FiniteDimensional ℂ (J n) := hd
    let : FiniteDimensional ℂ (E n).toLinearMap.range := hn.1
    let : FiniteDimensional ℂ (E n).kerᗮ :=
      FiniteDimensional.of_injective _ (kerOrthogonalEquiv (E n)).injective
    have hg : ‖(J n).starProjection - (E n).kerᗮ.starProjection‖ ≤ f n + f n / (1-f n) := by
      apply gap _ _ (heq.trans ((kerOrthogonalEquiv (E n)).finrank_eq.symm)) (abs_nonneg _) hf1
      intro x hx
      rw [(E n).ker.orthogonal_orthogonal] at hx
      exact (hcross x (show E n x = 0 from hx)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg x))
    have hl := kernel_gap (E n) D hId hIdD
    calc
      _ ≤ ‖(J n).starProjection - (E n).kerᗮ.starProjection‖ +
          ‖(E n).kerᗮ.starProjection - D.kerᗮ.starProjection‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hg hl
  have hzero : Tendsto (fun n => f n + f n / (1 - f n) + 2 * ‖E n - D‖) l (𝓝 0) := by
    have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hf
    have ht := (hE.sub (tendsto_const_nhds (x := D))).norm.const_mul 2
    simpa [D, E] using (hf.add (hf.div hden (by norm_num))).add ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound hzero

#print axioms gap
#print axioms kernel_gap
#print axioms cut_tendsto
end HilbertPolya.Spectral.OperatorCutGap
