import Spectral.OperatorPowerRoot
import Spectral.OperatorCutGap

noncomputable section
open Filter Set Polynomial ContinuousLinearMap Submodule
open scoped Topology InnerProductSpace

namespace HilbertPolya.Spectral.OperatorGramCut
open PowerRoot
open spectrum Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

private theorem sub_calc (ha : Positive A) (f g : C(ℝ,ℝ)) :
    calcOp (f - g) A = calcOp f A - calcOp g A := by
  have h := (approx_limit f ‖A‖).sub (approx_limit g ‖A‖)
  have h' : Tendsto (fun n => seg ‖A‖ (poly (approx f n - approx g n))) atTop
      (𝓝 (seg ‖A‖ (f - g))) := by
    change Tendsto _ _ (𝓝 (seg ‖A‖ f - seg ‖A‖ g))
    refine h.congr (fun n => ?_)
    ext x
    change (approx f n).eval (x : ℝ) - (approx g n).eval (x : ℝ) =
      (approx f n - approx g n).eval (x : ℝ)
    rw [eval_sub]
  have ht := calc_approx (f-g) ha le_rfl _ h'
  simp only [map_sub] at ht
  exact tendsto_nhds_unique ht ((calc_limit f ha).sub (calc_limit g ha))

private theorem mul_calc (ha : Positive A) (f g : C(ℝ,ℝ)) :
    calcOp (f * g) A = calcOp f A * calcOp g A := by
  have h := (approx_limit f ‖A‖).mul (approx_limit g ‖A‖)
  have h' : Tendsto (fun n => seg ‖A‖ (poly (approx f n * approx g n))) atTop
      (𝓝 (seg ‖A‖ (f * g))) := by
    change Tendsto _ _ (𝓝 (seg ‖A‖ f * seg ‖A‖ g))
    refine h.congr (fun n => ?_)
    ext x
    change (approx f n).eval (x : ℝ) * (approx g n).eval (x : ℝ) =
      (approx f n * approx g n).eval (x : ℝ)
    rw [eval_mul]
  have ht := calc_approx (f*g) ha le_rfl _ h'
  simp only [map_mul] at ht
  exact tendsto_nhds_unique ht ((calc_limit f ha).mul (calc_limit g ha))

private theorem calc_poly (ha : Positive A) (p : ℝ[X]) :
    calcOp (poly p) A = aeval A p := by
  exact (dist_le_zero.mp (by simpa only [dist_self] using calc_bound (poly p) ha le_rfl p)).symm

private def upper (c : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => max (x-c) 0, (continuous_id.sub continuous_const).max continuous_const⟩

private def lower (c : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => max (c-x) 0, (continuous_const.sub continuous_id).max continuous_const⟩

private theorem split (ha : Positive A) (c : ℝ) :
    calcOp (upper c) A - calcOp (lower c) A = A - (c : ℂ) • (1 : H →L[ℂ] H) := by
  rw [← sub_calc ha, show upper c - lower c = poly (X - C c) by
    ext x
    change max (x-c) 0 - max (c-x) 0 = (X - C c).eval x
    rw [eval_sub, eval_X, eval_C]
    rcases le_total c x with h | h
    · simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring, calc_poly ha, map_sub, aeval_X, aeval_C]
  congr 1

private theorem disjoint_parts (ha : Positive A) (c : ℝ) :
    calcOp (upper c) A * calcOp (lower c) A = 0 := by
  rw [← mul_calc ha, show upper c * lower c = poly 0 by
    ext x
    change max (x-c) 0 * max (c-x) 0 = (0 : ℝ[X]).eval x
    rcases le_total c x with h | h
    · simp [max_eq_right (sub_nonpos.mpr h)]
    · simp [max_eq_right (sub_nonpos.mpr h)], calc_poly ha, map_zero]

/-- The right singular cut is the orthogonal complement of the kernel of the
positive part of the shifted Gram operator. -/
def rightSpace (B : H →L[ℂ] H) (t : ℝ) : Submodule ℂ H :=
  (calcOp (upper (t^2)) (star B * B)).kerᗮ

instance (B : H →L[ℂ] H) (t : ℝ) : (rightSpace B t).HasOrthogonalProjection := by
  unfold rightSpace
  infer_instance

/-- This construction works even when the threshold itself is a singular value. -/
theorem rightCut (B : H →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t) :
    Contours.Cut B (rightSpace B t).starProjection t := by
  let G := star B * B
  have hG := gram_positive B
  let F := calcOp (upper (t^2)) G
  let L := calcOp (lower (t^2)) G
  have hF : Positive F := calc_positive (fun _ _ => le_max_right _ _) hG
  have hL : Positive L := calc_positive (fun _ _ => le_max_right _ _) hG
  have hs : F - L = G - ((t^2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := split hG _
  have hz : F * L = 0 := disjoint_parts hG _
  have hEq (x : H) : G x = F x - L x + ((t^2 : ℝ) : ℂ) • x := by
    have he := DFunLike.congr_fun hs x
    simp only [sub_apply, smul_apply, one_apply_eq_self] at he
    exact eq_add_of_sub_eq he.symm
  have hLzero (x : H) (hx : x ∈ F.kerᗮ) : L x = 0 := by
    have hsub : F.range ≤ L.ker := by
      rintro _ ⟨y, rfl⟩
      change L (F y) = 0
      have h' := congrArg star hz
      rw [star_mul, hF.1.star_eq, hL.1.star_eq, star_zero] at h'
      exact DFunLike.congr_fun h' y
    have hclose : closure (F.range : Set H) ⊆ L.ker :=
      closure_minimal hsub L.isClosed_ker
    rw [F.orthogonal_ker, ← star_eq_adjoint, hF.1.star_eq] at hx
    exact show L x = 0 from hclose hx
  have hAker (x : H) (hx : x ∈ F.ker) : G x ∈ F.ker := by
    change F (G x) = 0
    have h0 : F x = 0 := hx
    have hl : F (L x) = 0 := DFunLike.congr_fun hz x
    rw [hEq, map_add, map_sub, map_smul, h0, hl]
    simp
  have energy (x : H) : (⟪x, G x⟫_ℂ).re = ‖B x‖ ^ 2 := by
    change (⟪x, adjoint B (B x)⟫_ℂ).re = _
    rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have ec (x : H) : ‖B x‖ ^ 2 =
      (⟪x,F x⟫_ℂ).re - (⟪x,L x⟫_ℂ).re + t^2 * ‖x‖^2 := by
    rw [← energy, hEq]
    simp only [inner_add_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      Complex.add_re, Complex.sub_re]
    congr 1
    change (Complex.ofReal (t ^ 2) * (Complex.ofReal ‖x‖) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have high (x : H) (hx : x ∈ F.kerᗮ) : t * ‖x‖ ≤ ‖B x‖ := by
    have h := ec x
    rw [hLzero _ hx, inner_zero_right, Complex.zero_re, sub_zero] at h
    apply (sq_le_sq₀ (mul_nonneg ht (norm_nonneg x)) (norm_nonneg _)).mp
    rw [mul_pow, h]
    exact le_add_of_nonneg_left (hF.2 x)
  have low (x : H) (hx : x ∈ F.ker) : ‖B x‖ ≤ t * ‖x‖ := by
    have h := ec x
    rw [show F x = 0 from hx, inner_zero_right, Complex.zero_re, zero_sub] at h
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg x))).mp
    rw [mul_pow]
    linarith only [h, hL.2 x]
  refine ⟨(rightSpace B t).isIdempotentElem_starProjection, ?_, ?_⟩
  · intro x
    let u := F.kerᗮ.starProjection x
    let v := F.ker.starProjection x
    have hu : u ∈ F.kerᗮ := starProjection_apply_mem _ _
    have hv : v ∈ F.ker := starProjection_apply_mem _ _
    have huv : ⟪B u, B v⟫_ℂ = 0 := by
      rw [← adjoint_inner_right]
      exact ((mem_orthogonal' _ _).mp hu) (G v) (hAker _ hv)
    have hdecomp : u + v = x := by
      rw [add_comm]
      exact F.ker.starProjection_add_starProjection_orthogonal x
    have hmono : ‖B u‖ ≤ ‖B x‖ := by
      have hsq : ‖B x‖^2 = ‖B u‖^2 + ‖B v‖^2 := by
        rw [← hdecomp, map_add]
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (B u) (B v) huv
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hsq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (high u hu).trans hmono
  · intro x hx
    apply low
    have hp : F.kerᗮ.starProjection x = 0 := hx
    simpa only [F.ker.orthogonal_orthogonal] using
      ((F.kerᗮ.starProjection_apply_eq_zero_iff).mp hp)

omit [CompleteSpace H] in
private theorem eigen_pow {x : H} {z : ℂ} (hx : A x = z • x) (m : ℕ) :
    (A ^ m) x = z ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => simp only [pow_succ, mul_apply_eq_comp, hx, map_smul, ih, smul_smul, mul_comm]

private theorem eigen_calc (ha : Positive A) (f : C(ℝ,ℝ)) {x : H} {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) ‖A‖) (hx : A x = (z : ℂ) • x) :
    calcOp f A x = (f z : ℂ) • x := by
  have hpoly (p : ℝ[X]) : (aeval A p : H →L[ℂ] H) x = ((p.eval z : ℝ) : ℂ) • x := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_apply, hp, hq, eval_add, Complex.ofReal_add, add_smul]
    | monomial m c =>
      rw [aeval_monomial]
      change (c : ℂ) • ((A ^ m) x) = ((eval z (monomial m c) : ℝ) : ℂ) • x
      rw [eigen_pow hx, eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, smul_smul]
  have hh := ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto _).comp (calc_limit f ha)
  let ev : C(Icc (0 : ℝ) ‖A‖, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨z,hz⟩
  have hl : Tendsto (fun n => (approx f n).eval z) atTop (𝓝 (f z)) :=
    (ev.continuous.tendsto _).comp (approx_limit f ‖A‖)
  have hscalar := ((Complex.continuous_ofReal.tendsto (f z)).comp hl).smul
    (tendsto_const_nhds (x := x))
  exact tendsto_nhds_unique hh (hscalar.congr (fun n => (hpoly (approx f n)).symm))

/-- On every eigenvector of the positive normalized power, the cut acts by
the step function with a strict threshold. -/
theorem rightCut_eigen {S : H →L[ℂ] H} {k : ℕ} (hk : 0 < k) {r z : ℝ}
    (hr : 0 ≤ r) (hz : 0 ≤ z) {x : H}
    (hx : Ck k S x = (z : ℂ) • x) :
    (rightSpace (S^k) (r^k)).starProjection x = if r < z then x else 0 := by
  let B := S ^ k
  let G := star B * B
  let F := calcOp (upper ((r^k)^2)) G
  change F.kerᗮ.starProjection x = _
  by_cases hx0 : x = 0
  · simp [hx0]
  have hg : G x = ((z^(2*k) : ℝ) : ℂ) • x := by
    rw [Complex.ofReal_pow, ← eigen_pow hx, Ck_pow hk]
  have hnorm : z^(2*k) ≤ ‖G‖ := by
    have hle := G.le_opNorm x
    rw [hg, norm_smul, Complex.norm_of_nonneg (pow_nonneg hz _)] at hle
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx0)
  have he := eigen_calc (gram_positive B) (upper ((r^k)^2))
    ⟨pow_nonneg hz _, hnorm⟩ hg
  change F x = ((max (z^(2*k) - (r^k)^2) 0 : ℝ) : ℂ) • x at he
  have hpow (a : ℝ) : (a^k)^2 = a^(2*k) := by rw [← pow_mul, Nat.mul_comm]
  rw [hpow] at he
  by_cases ht : r < z
  · simp only [ht, ↓reduceIte, F.kerᗮ.starProjection_eq_self_iff]
    have hp : 0 < z^(2*k) - r^(2*k) :=
      sub_pos.mpr (pow_lt_pow_left₀ ht hr (by positivity))
    rw [max_eq_left hp.le] at he
    have hmem : F x ∈ F.kerᗮ := by
      rw [F.orthogonal_ker, ← star_eq_adjoint, (calc_star _ (gram_positive B)).star_eq]
      exact subset_closure ⟨x, rfl⟩
    rw [he] at hmem
    exact (smul_mem_iff _ (Complex.ofReal_ne_zero.mpr hp.ne')).mp hmem
  · simp only [ht, ↓reduceIte, F.kerᗮ.starProjection_apply_eq_zero_iff,
      F.ker.orthogonal_orthogonal]
    rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hz (le_of_not_gt ht) _))] at he
    exact show F x = 0 by simpa using he

/-- Compact positive normalized powers have a complete eigenspace
decomposition. This formula gives the cut action on each complex eigenspace. -/
theorem rightCut_complex_eigen {S : H →L[ℂ] H} {k : ℕ} (hk : 0 < k) {r : ℝ}
    (hr : 0 ≤ r) {z : ℂ} {x : H} (hx : Ck k S x = z • x) :
    (rightSpace (S^k) (r^k)).starProjection x = if r < z.re then x else 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hp := Ck_positive k S
  have he : Module.End.HasEigenvalue (Ck k S).toLinearMap z :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩
  have hz := hp.1.isSymmetric.conj_eigenvalue_eq_self he
  have hzreal : (z.re : ℂ) = z := by
    exact RCLike.conj_eq_iff_re.mp hz
  have hzn : 0 ≤ z.re := by
    have hh := hp.2 x
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K] at hh
    change 0 ≤ (z * (Complex.ofReal ‖x‖)^2).re at hh
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hh
    exact nonneg_of_mul_nonneg_left hh (pow_pos (norm_pos_iff.mpr hx0) 2)
  exact rightCut_eigen hk hr hzn (hzreal ▸ hx)

/-- The actual right singular cuts converge jointly as the input and powers tend
to their respective limits. The filter may be the product of the two cutoffs. -/
theorem rightCut_limit {T : H →L[ℂ] H} {r : ℝ} (hc : IsCompactOperator T) (hr : 0 < r)
    (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T)
    {ι : Type*} {l : Filter ι} {U : ι → H →L[ℂ] H} (hU : Tendsto U l (𝓝 T))
    {k : ι → ℕ} (hk : Tendsto k l atTop) :
    Tendsto (fun n => (rightSpace (U n ^ k n) (r ^ k n)).starProjection) l
      (𝓝 (Contours.outer r T).kerᗮ.starProjection) :=
  OperatorCutGap.cut_tendsto hc hr h hU hk
    (Eventually.of_forall fun _ => rightCut _ (pow_nonneg hr.le _))

/-- For idempotent D the orthogonal kernel complement is the actual adjoint range. -/
theorem adjoint_range (D : H →L[ℂ] H) (hD : D * D = D) :
    D.kerᗮ = D.adjoint.range := by
  have hA : D.adjoint * D.adjoint = D.adjoint := by
    simpa only [star_mul, star_eq_adjoint] using congrArg star hD
  have hclosed : IsClosed (D.adjoint.range : Set H) := by
    have hset : (D.adjoint.range : Set H) = {x | D.adjoint x = x} := by
      ext x
      exact ⟨Annulus.fixed_of_mem hA, fun hx => ⟨x,hx⟩⟩
    rw [hset]
    exact isClosed_eq D.adjoint.continuous continuous_id
  rw [D.orthogonal_ker, hclosed.submodule_topologicalClosure_eq]

#print axioms rightSpace
#print axioms rightCut
#print axioms rightCut_eigen
#print axioms rightCut_complex_eigen
#print axioms rightCut_limit
#print axioms adjoint_range
end HilbertPolya.Spectral.OperatorGramCut
