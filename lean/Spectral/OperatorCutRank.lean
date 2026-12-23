import Spectral.OperatorSpectralJump

set_option autoImplicit false

namespace HilbertPolya.Spectral.OperatorCutRank

open Set Metric spectrum Filter Module End
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open PowerRoot OperatorGramCut OperatorSpectralJump

theorem gap_at_modulus {T : H →L[ℂ] H} (hc : IsCompactOperator T) {d : ℝ} (hd : 0 < d) :
    ∃ a c : ℝ, 0 < a ∧ a < d ∧ d < c ∧
      sphere (0 : ℂ) a ⊆ resolventSet ℂ T ∧ sphere (0 : ℂ) c ⊆ resolventSet ℂ T ∧
      ∀ z ∈ spectrum ℂ T, a ≤ ‖z‖ → ‖z‖ ≤ c → ‖z‖ = d := by
  let F := {z : ℂ | z ∈ spectrum ℂ T ∧ d / 2 ≤ ‖z‖}
  let S := ((fun z : ℂ => ‖z‖) '' F) \ {d}
  have hf : F.Finite := OperatorEigenFinite.finite_spectrum_norm_ge T hc (by positivity)
  have hS : S.Finite := (hf.image _).sdiff
  have hdS : d ∈ Sᶜ := by simp [S]
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl d hdS
  let e := min (d/4) (ε/2)
  have he : 0 < e := by dsimp [e]; positivity
  have hed : e ≤ d / 4 := min_le_left _ _
  have heε : e < ε := (min_le_right _ _).trans_lt (by linarith)
  have ha : 0 < d - e := by linarith
  have hac : d - e < d + e := by linarith
  have hisol (z : ℂ) (hz : z ∈ spectrum ℂ T) (hlo : d-e ≤ ‖z‖) (hhi : ‖z‖ ≤ d+e) :
      ‖z‖ = d := by
    by_contra hne
    have hh : ‖z‖ ∈ ball d ε := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact hsub hh ⟨⟨z, ⟨hz, by linarith⟩, rfl⟩, hne⟩
  refine ⟨d-e,d+e,ha,by linarith,by linarith,?_ ,?_ ,hisol⟩
  · intro z hz
    have hz' := mem_sphere_zero_iff_norm.mp hz
    by_contra hs
    have heq := hisol z hs hz'.ge (hz'.le.trans hac.le)
    linarith
  · intro z hz
    have hz' := mem_sphere_zero_iff_norm.mp hz
    by_contra hs
    have heq := hisol z hs (hac.le.trans hz'.ge) hz'.le
    linarith

/-- Orthogonal projection identifies the contour kernel complement with the
range of the (possibly nonorthogonal) contour idempotent. -/
noncomputable def range_equiv (D : H →L[ℂ] H) : D.kerᗮ ≃ₗ[ℂ] D.toLinearMap.range := by
  let f : D.kerᗮ →ₗ[ℂ] D.toLinearMap.range :=
    D.toLinearMap.rangeRestrict.comp D.kerᗮ.subtype
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    have hxD : D x.val = 0 := congrArg Subtype.val hx
    have hxK : x.val ∈ D.ker := hxD
    exact (Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint D.ker)) x.val hxK x.property
  · rintro ⟨y, x, rfl⟩
    let q := D.kerᗮ.starProjection x
    have hq : q ∈ D.kerᗮ := D.kerᗮ.starProjection_apply_mem x
    have hx : x-q ∈ D.ker := by
      rw [← D.ker.orthogonal_orthogonal]
      exact D.kerᗮ.sub_starProjection_mem_orthogonal x
    refine ⟨⟨q,hq⟩, Subtype.ext ?_⟩
    change D q = D x
    change D (x-q) = 0 at hx
    rw [map_sub, sub_eq_zero] at hx
    exact hx.symm

theorem isolated_cut_rank {T B : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hB : Tendsto (fun n : ℕ => Ck (n+1) T) atTop (𝓝 B)) {d : ℝ} (hd : 0 < d) :
    ∃ a c : ℝ, 0 < a ∧ a < d ∧ d < c ∧
      sphere (0 : ℂ) a ⊆ resolventSet ℂ T ∧ sphere (0 : ℂ) c ⊆ resolventSet ℂ T ∧
      (∀ z ∈ spectrum ℂ T, a ≤ ‖z‖ → ‖z‖ ≤ c → ‖z‖ = d) ∧
      finrank ℂ (Contours.outer a T).toLinearMap.range =
        finrank ℂ (Contours.outer c T).toLinearMap.range +
        finrank ℂ (eigenspace B.toLinearMap (d : ℂ)) := by
  obtain ⟨a,c,ha,had,hdc,hra,hrc,hi⟩ := gap_at_modulus hc hd
  obtain ⟨hp,hBc⟩ := OperatorPositiveLimit.compact_positive_limit hB
    (Eventually.of_forall fun n => Ck_positive _ T)
    (Eventually.of_forall fun n => Ck_compact (Nat.succ_pos n) hc)
  have hcc := hd.trans hdc
  have hcut (r : ℝ) (hr : 0 < r) (hres : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
      rightSpace B r = (Contours.outer r T).kerᗮ := by
    simpa only [Submodule.range_starProjection] using
      congrArg (fun F : H →L[ℂ] H => F.toLinearMap.range)
        (OperatorLimitCut.reference_cut hc hB hr hres)
  have hleft := hcut a ha hra
  have hright := hcut c hcc hrc
  let D := Contours.outer a T
  let : FiniteDimensional ℂ D.toLinearMap.range :=
    Annulus.finite_of_compact_projection (Contours.idempotent ha hra) (Contours.compact ha hra hc)
  let : FiniteDimensional ℂ (rightSpace B a) := hleft ▸
    FiniteDimensional.of_injective _ (range_equiv D).injective
  have hz (z : ℂ) (hez : HasEigenvalue B.toLinearMap z) (hza : a < z.re) (hzc : z.re ≤ c) :
      z = (d : ℂ) := by
    have hre : (z.re : ℂ) = z :=
      RCLike.conj_eq_iff_re.mp (hp.1.isSymmetric.conj_eigenvalue_eq_self hez)
    have hrz : 0 < z.re := ha.trans hza
    obtain ⟨w,hw,hwz⟩ := eigenvalue_has_modulus hc hB hrz (hre.symm ▸ hez)
    exact hre.symm.trans (congrArg Complex.ofReal (hwz.symm.trans (hi w hw
      (hza.le.trans_eq hwz.symm) (hwz.trans_le hzc))))
  have hdim := cut_finrank hBc hp ha.le had hdc.le hz
  rw [hleft,hright,(range_equiv (Contours.outer a T)).finrank_eq,
    (range_equiv (Contours.outer c T)).finrank_eq] at hdim
  exact ⟨a,c,ha,had,hdc,hra,hrc,hi,hdim⟩

#print axioms gap_at_modulus
#print axioms range_equiv
#print axioms isolated_cut_rank
end HilbertPolya.Spectral.OperatorCutRank