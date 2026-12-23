import Spectral.OperatorGramCut
import Spectral.OperatorEigenNorm
import Spectral.OperatorPositiveLimit

set_option autoImplicit false
open Filter Metric Set spectrum ContinuousLinearMap
open scoped Topology

namespace HilbertPolya.Spectral.OperatorLimitCut
open PowerRoot OperatorGramCut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem ext_eigen {Q A B : H →L[ℂ] H} (hc : IsCompactOperator Q)
    (hs : IsSelfAdjoint Q)
    (he : ∀ (z : ℂ) (x : H), Q x = z • x → A x = B x) : A = B := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply OperatorEigenNorm.norm_le Q _ hc hs le_rfl (fun _ => 0)
  · simp
  · intro z x hx
    rw [sub_apply, he z x (Module.End.mem_eigenspace_iff.mp hx), sub_self, zero_smul]

private theorem positive_cut_eigen {Q : H →L[ℂ] H} (hp : Positive Q) {s : ℝ}
    (hs : 0 ≤ s) {z : ℂ} {x : H} (hx : Q x = z • x) :
    (rightSpace Q s).starProjection x = if s < z.re then x else 0 := by
  have he : Ck 1 Q = Q := Ck_unique (by decide) Q hp (by simp [hp.1.star_eq, pow_two])
  simpa only [pow_one] using rightCut_complex_eigen (k := 1) (S := Q) (by decide) hs (he.symm ▸ hx)

private theorem power_cut {U : H →L[ℂ] H} (hc : IsCompactOperator U)
    {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) :
    Contours.Cut (Ck k U) (rightSpace (U ^ k) (s ^ k)).starProjection s ∧
      Commute (Ck k U) (rightSpace (U ^ k) (s ^ k)).starProjection := by
  let Q := Ck k U
  let P := (rightSpace (U ^ k) (s ^ k)).starProjection
  have hp : Positive Q := Ck_positive k U
  have hqc : IsCompactOperator Q := Ck_compact hk hc
  have he : P = (rightSpace Q s).starProjection := by
    apply ext_eigen hqc hp.1
    intro z x hx
    rw [rightCut_complex_eigen hk hs hx, positive_cut_eigen hp hs hx]
  change Contours.Cut Q P s ∧ Commute Q P
  refine ⟨by rw [he]; exact rightCut Q hs, ?_⟩
  change Q * P = P * Q
  apply ext_eigen hqc hp.1
  intro z x hx
  have hpx := rightCut_complex_eigen hk hs hx
  change P x = _ at hpx
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hx, map_smul, hpx]
  split_ifs <;> simp [hx]

/-- The limit commutes with the orthogonal contour cut, with strict separation
on its two summands supplied by neighboring circles. -/
theorem split {ι : Type*} {l : Filter ι} [NeBot l] {U : ι → H →L[ℂ] H}
    {T B : H →L[ℂ] H} (hc : IsCompactOperator T) (hU : Tendsto U l (𝓝 T))
    (hUc : ∀ᶠ i in l, IsCompactOperator (U i)) {k : ι → ℕ} (hk : Tendsto k l atTop)
    (hB : Tendsto (fun i => Ck (k i) (U i)) l (𝓝 B)) {r : ℝ} (hr : 0 < r)
    (hres : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    let P := (Contours.outer r T).kerᗮ.starProjection
    ∃ a b : ℝ, 0 < a ∧ a < r ∧ r < b ∧ Commute B P ∧
      (∀ x : H, P x = 0 → ‖B x‖ ≤ a * ‖x‖) ∧
      (∀ x : H, b * ‖P x‖ ≤ ‖B x‖) := by
  dsimp only
  let P := (Contours.outer r T).kerᗮ.starProjection
  obtain ⟨a, b, M, ha, har, hrb, _, hnear⟩ := Contours.nearby hr hres
  obtain ⟨circles, hleft, hright⟩ := hnear.self_of_nhds
  have hPa : Contours.outer a T = Contours.outer r T := by rw [Contours.outer_eq, hleft]
  have hPb : Contours.outer b T = Contours.outer r T := by rw [Contours.outer_eq, hright]
  let Q i := Ck (k i) (U i)
  let J (s : ℝ) i := (rightSpace (U i ^ k i) (s ^ k i)).starProjection
  have hJa : Tendsto (J a) l (𝓝 P) := by
    simpa only [P, J, hPa] using rightCut_limit hc ha circles.left hU hk
  have hJb : Tendsto (J b) l (𝓝 P) := by
    simpa only [P, J, hPb] using rightCut_limit hc (hr.trans hrb) circles.right hU hk
  have hcuts (s : ℝ) (hs : 0 ≤ s) :
      ∀ᶠ i in l, Contours.Cut (Q i) (J s i) s ∧ Commute (Q i) (J s i) := by
    filter_upwards [hUc, hk.eventually (eventually_gt_atTop (0 : ℕ))] with i hi hki
    exact power_cut hi hki hs
  have hA := hcuts a ha.le
  have hD := hcuts b (hr.trans hrb).le
  have happly {F : ι → H →L[ℂ] H} {A : H →L[ℂ] H} (hF : Tendsto F l (𝓝 A))
      (x : H) : Tendsto (fun i => F i x) l (𝓝 (A x)) :=
    ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto A).comp hF
  refine ⟨a, b, ha, har, hrb, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hB.mul hJa) (hJa.mul hB)
      (hA.mono fun _ hi => hi.2.eq)
  · intro x hx
    change P x = 0 at hx
    have hy := (tendsto_const_nhds (x := x)).sub (happly hJa x)
    have hlim : Tendsto (fun i => x - J a i x) l (𝓝 x) := by simpa only [hx, sub_zero] using hy
    have hEval : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
      Continuous.clm_apply continuous_fst continuous_snd
    have hProd := (hEval.tendsto (B, x)).comp (hB.prodMk_nhds hlim)
    apply le_of_tendsto_of_tendsto hProd.norm (hlim.norm.const_mul a)
    filter_upwards [hA] with i hi
    apply hi.1.low
    have hproj : J a i (J a i x) = J a i x := DFunLike.congr_fun hi.1.project x
    simp only [map_sub, hproj, sub_self]
  · intro x
    exact le_of_tendsto_of_tendsto ((happly hJb x).norm.const_mul b) (happly hB x).norm
      (hD.mono fun _ hi => hi.1.high x)

/-- At an admissible radius the strict cut of every compact-family norm
limit is the orthogonal projection onto the complement of the Riesz kernel. -/
theorem strict_cut {ι : Type*} {l : Filter ι} [NeBot l] {U : ι → H →L[ℂ] H}
    {T B : H →L[ℂ] H} (hc : IsCompactOperator T) (hU : Tendsto U l (𝓝 T))
    (hUc : ∀ᶠ i in l, IsCompactOperator (U i)) {k : ι → ℕ} (hk : Tendsto k l atTop)
    (hB : Tendsto (fun i => Ck (k i) (U i)) l (𝓝 B)) {r : ℝ} (hr : 0 < r)
    (hres : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    (rightSpace B r).starProjection = (Contours.outer r T).kerᗮ.starProjection := by
  let P := (Contours.outer r T).kerᗮ.starProjection
  obtain ⟨hp, hBc⟩ := OperatorPositiveLimit.compact_positive_limit hB
    (Eventually.of_forall fun i => Ck_positive (k i) (U i))
    (by
      filter_upwards [hUc, hk.eventually (eventually_gt_atTop (0 : ℕ))] with i hi hki
      exact Ck_compact hki hi)
  obtain ⟨a, b, ha, har, hrb, hcomm, hlo, hhigh⟩ := split hc hU hUc hk hB hr hres
  have hid (x : H) : P (P x) = P x :=
    DFunLike.congr_fun (Contours.outer r T).kerᗮ.isIdempotentElem_starProjection x
  apply ext_eigen hBc hp.1
  intro z x hx
  rw [positive_cut_eigen hp hr.le hx]
  by_cases hx0 : x = 0
  · subst x
    split_ifs <;> simp
  have he : Module.End.HasEigenvalue B.toLinearMap z :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩
  have hzreal : (z.re : ℂ) = z :=
    RCLike.conj_eq_iff_re.mp (hp.1.isSymmetric.conj_eigenvalue_eq_self he)
  have hzn : 0 ≤ z.re := by
    have hh := hp.2 x
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K] at hh
    change 0 ≤ (z * (Complex.ofReal ‖x‖)^2).re at hh
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hh
    exact nonneg_of_mul_nonneg_left hh (pow_pos (norm_pos_iff.mpr hx0) 2)
  have hnorm : ‖z‖ = z.re :=
    (congrArg (fun w : ℂ => ‖w‖) hzreal.symm).trans (Complex.norm_of_nonneg hzn)
  have hpx : B (P x) = z • P x := by
    calc
      B (P x) = P (B x) := DFunLike.congr_fun hcomm.eq x
      _ = z • P x := by rw [hx, map_smul]
  by_cases hzx : r < z.re
  · simp only [hzx, ↓reduceIte]
    have hker : P (x - P x) = 0 := by rw [map_sub, hid, sub_self]
    have hsmall := hlo (x - P x) hker
    rw [map_sub, hx, hpx, ← smul_sub, norm_smul, hnorm] at hsmall
    by_contra hne
    have hn : 0 < ‖x - P x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (har.trans hzx).not_ge (le_of_mul_le_mul_right hsmall hn)
  · simp only [hzx, ↓reduceIte]
    have hlarge := hhigh (P x)
    rw [hid, hpx, norm_smul, hnorm] at hlarge
    by_contra hne
    exact hzx (hrb.trans_le (le_of_mul_le_mul_right hlarge (norm_pos_iff.mpr (Ne.symm hne))))

/-- In particular this applies to the reference limit along the powers of T. -/
theorem reference_cut {T B : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hB : Tendsto (fun n : ℕ => Ck (n + 1) T) atTop (𝓝 B))
    {r : ℝ} (hr : 0 < r) (hres : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    (rightSpace B r).starProjection = (Contours.outer r T).kerᗮ.starProjection := by
  have hk : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  exact strict_cut hc tendsto_const_nhds (Eventually.of_forall fun _ => hc) hk hB hr hres

#print axioms split
#print axioms strict_cut
#print axioms reference_cut

end HilbertPolya.Spectral.OperatorLimitCut
