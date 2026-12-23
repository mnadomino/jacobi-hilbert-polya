import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Fixed normalized powers in paper/powers.tex §§3–4. We construct the
continuous calculus on positive operators by uniform real polynomial
approximation. The polynomial norm bound uses finite Krylov spaces. -/

noncomputable section
set_option autoImplicit false
open Filter Topology Polynomial ContinuousLinearMap
open scoped InnerProductSpace

namespace HilbertPolya.Spectral.PowerRoot
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Positive (A : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint A ∧ ∀ x, 0 ≤ (⟪x,A x⟫_ℂ).re

theorem gram_positive (T : H →L[ℂ] H) : Positive (star T * T) := by
  refine ⟨IsSelfAdjoint.star_mul_self _,fun x => ?_⟩
  change 0 ≤ (⟪x,adjoint T (T x)⟫_ℂ).re
  rw [adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ) (x := T x)

def compress (U : Submodule ℂ H) [CompleteSpace U] (A : H →L[ℂ] H) : U →L[ℂ] U :=
  U.orthogonalProjectionOnto ∘L A ∘L U.subtypeL

def extend (U : Submodule ℂ H) [CompleteSpace U] (A : U →L[ℂ] U) : H →L[ℂ] H :=
  U.subtypeL ∘L A ∘L U.orthogonalProjectionOnto

theorem positive_compress (U : Submodule ℂ H) [CompleteSpace U] {A : H →L[ℂ] H}
    (h : Positive A) : Positive (compress U A) := by
  constructor
  · rw [isSelfAdjoint_iff', compress, adjoint_comp, adjoint_comp,
      Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
      isSelfAdjoint_iff'.mp h.1]
    rfl
  · intro x
    change 0 ≤ (⟪x,U.orthogonalProjectionOnto (A x)⟫_ℂ).re
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact h.2 _

omit [CompleteSpace H] in
theorem norm_compress_le (U : Submodule ℂ H) [CompleteSpace U] (A : H →L[ℂ] H) :
    ‖compress U A‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x =>
    (U.norm_orthogonalProjectionOnto_apply_le (A x)).trans (A.le_opNorm x)

private theorem poly_ind {P : ℝ[X] → Prop} (p : ℝ[X])
    (hc : ∀ a, P (C a)) (ha : ∀ q r, P q → P r → P (q+r))
    (hx : ∀ q, P q → P (X*q)) : P p := by
  induction p using Polynomial.induction_on with
  | C a => exact hc a
  | add q r hq hr => exact ha _ _ hq hr
  | monomial n a ih =>
    rw [pow_succ',mul_left_comm]
    exact hx _ ih

omit [CompleteSpace H] in
private theorem const_apply (A : H →L[ℂ] H) (a : ℝ) (x : H) :
    aeval A (C a) x = (a:ℂ) • x := by
  rw [aeval_C,Algebra.algebraMap_eq_smul_one,smul_apply,one_apply_eq_self]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

omit [CompleteSpace H] in
theorem polynomial_eigen (A : H →L[ℂ] H) {v : H} {t : ℝ}
    (hv : A v = (t:ℂ) • v) (p : ℝ[X]) :
    aeval A p v = (↑(p.eval t) : ℂ) • v := by
  induction p using poly_ind with
  | hc a => rw [const_apply,eval_C]
  | ha p q hp hq => rw [map_add,add_apply,hp,hq,eval_add,Complex.ofReal_add,add_smul]
  | hx q hq =>
    rw [map_mul,aeval_X,mul_apply_eq_comp,hq,map_smul,hv,smul_smul,eval_mul,eval_X,
      Complex.ofReal_mul,mul_comm]

private theorem polynomial_star {A : H →L[ℂ] H} (h : IsSelfAdjoint A) (p : ℝ[X]) :
    IsSelfAdjoint (aeval A p) := by
  induction p using poly_ind with
  | hc a =>
    rw [aeval_C,Algebra.algebraMap_eq_smul_one]
    exact (IsSelfAdjoint.all a).smul (IsSelfAdjoint.one _)
  | ha p q hp hq => rw [map_add]; exact hp.add hq
  | hx q hq =>
    have hc := (Commute.all X q).map (aeval A)
    rw [aeval_X] at hc
    rw [map_mul,aeval_X,IsSelfAdjoint,star_mul,h.star_eq,hq.star_eq]
    exact hc.eq.symm

private theorem finite_bound [FiniteDimensional ℂ H] {A : H →L[ℂ] H} (ha : Positive A)
    {R b : ℝ} (hR : ‖A‖ ≤ R) (p : ℝ[X]) (hb : 0 ≤ b)
    (hp : ∀ t ∈ Set.Icc 0 R, |p.eval t| ≤ b) (x : H) :
    ‖aeval A p x‖ ≤ b * ‖x‖ := by
  let h := ha.1.isSymmetric
  let e := h.eigenvectorBasis rfl
  let t := h.eigenvalues rfl
  have hev (i) : A (e i) = (t i:ℂ) • e i := h.apply_eigenvectorBasis rfl i
  have ht (i) : t i ∈ Set.Icc 0 R := by
    have h₁ := ha.2 (e i)
    have h₂ := A.le_opNorm (e i)
    rw [hev,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.1 i] at h₁
    rw [hev,norm_smul,e.orthonormal.1 i,Complex.norm_real,Real.norm_eq_abs] at h₂
    simp only [mul_one] at h₂
    exact ⟨by simpa using h₁, (le_abs_self _).trans (h₂.trans hR)⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← e.sum_sq_norm_inner_right,← e.sum_sq_norm_inner_right x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hs := (polynomial_star ha.1 p).isSymmetric
  have he : ⟪e i,aeval A p x⟫_ℂ = ⟪aeval A p (e i),x⟫_ℂ := (hs _ _).symm
  rw [he,polynomial_eigen A (hev i),inner_smul_left,norm_mul,RCLike.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hp _ (ht i)) 2) (sq_nonneg _)

#check Positive
#print axioms Positive
#check gram_positive
#print axioms gram_positive
#check compress
#print axioms compress
#check extend
#print axioms extend
#check positive_compress
#print axioms positive_compress
#check norm_compress_le
#print axioms norm_compress_le
#check polynomial_eigen
#print axioms polynomial_eigen
omit [CompleteSpace H] in
private theorem local_eval (A : H →L[ℂ] H) (p : ℝ[X]) (x : H) :
    ∃ s : Finset H, ∀ (U : Submodule ℂ H) [CompleteSpace U], (∀ y ∈ s, y ∈ U) →
      ∀ u : U, (u : H) = x → (aeval (compress U A) p u : H) = aeval A p x := by
  classical
  induction p using poly_ind with
  | hc a =>
    refine ⟨∅, fun U _ _ u hu => ?_⟩
    rw [const_apply,const_apply,Submodule.coe_smul_of_tower,hu]
  | ha p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s ∪ t,fun U _ h u hu => ?_⟩
    rw [map_add,map_add,add_apply,add_apply,Submodule.coe_add,
      hs U (fun y hy => h y (Finset.mem_union_left _ hy)) u hu,
      ht U (fun y hy => h y (Finset.mem_union_right _ hy)) u hu]
  | hx q hq =>
    obtain ⟨s,hs⟩ := hq
    refine ⟨insert (A (aeval A q x)) s,fun U _ h u hu => ?_⟩
    rw [map_mul,map_mul,aeval_X,aeval_X,mul_apply_eq_comp,mul_apply_eq_comp]
    change U.starProjection (A (aeval (compress U A) q u)) = _
    rw [hs U (fun y hy => h y (Finset.mem_insert_of_mem hy)) u hu]
    exact U.starProjection_eq_self_iff.mpr (h _ (Finset.mem_insert_self _ _))

theorem polynomial_bound {A : H →L[ℂ] H} (ha : Positive A) {R b : ℝ}
    (hR : ‖A‖ ≤ R) (p : ℝ[X]) (hb : 0 ≤ b)
    (hp : ∀ t ∈ Set.Icc 0 R, |p.eval t| ≤ b) : ‖aeval A p‖ ≤ b := by
  classical
  apply opNorm_le_bound _ hb
  intro x
  obtain ⟨s,hs⟩ := local_eval A p x
  let U := Submodule.span ℂ (↑(insert x s : Finset H) : Set H)
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)
  let u : U := ⟨x,Submodule.subset_span (Finset.mem_insert_self _ _)⟩
  rw [← hs U (fun _ hy => Submodule.subset_span (Finset.mem_insert_of_mem hy)) u rfl]
  exact finite_bound (positive_compress U ha) ((norm_compress_le U A).trans hR) p hb hp u

#check polynomial_bound
#print axioms polynomial_bound

/-- Restrict an approximation problem to the positive interval [0,R]. -/
def seg (R : ℝ) (f : C(ℝ,ℝ)) : C(Set.Icc 0 R,ℝ) :=
  ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩

def poly (p : ℝ[X]) : C(ℝ,ℝ) := ⟨fun x => p.eval x, p.continuous⟩

private theorem approximate (f : C(ℝ,ℝ)) (n : ℕ) :
    ∃ p : ℝ[X], ∀ x ∈ Set.Icc 0 (n:ℝ), |p.eval x - f x| < 1 / ((n:ℝ)+1) :=
  exists_polynomial_near_of_continuousOn _ _ f f.continuous.continuousOn _ (by positivity)

def approx (f : C(ℝ,ℝ)) (n : ℕ) := (approximate f n).choose

theorem approx_limit (f : C(ℝ,ℝ)) (R : ℝ) :
    Tendsto (fun n => seg R (poly (approx f n))) atTop (𝓝 (seg R f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  exact ((approximate f n).choose_spec x ⟨x.property.1,x.property.2.trans hn⟩).le

private theorem eval_bound {A : H →L[ℂ] H} (ha : Positive A) {R : ℝ} (hr : ‖A‖ ≤ R)
    (p q : ℝ[X]) : dist (aeval A p) (aeval A q) ≤ dist (seg R (poly p)) (seg R (poly q)) := by
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  refine polynomial_bound ha hr _ (norm_nonneg _) fun t ht => ?_
  rw [eval_sub,← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm (seg R (poly p) - seg R (poly q)) ⟨t,ht⟩

/-- The continuous calculus on positive operators. Only values on
[0,‖A‖] enter, as witnessed by calc_bound. -/
def calcOp (f : C(ℝ,ℝ)) (A : H →L[ℂ] H) :=
  limUnder atTop fun n => aeval A (approx f n)

theorem calc_limit (f : C(ℝ,ℝ)) {A : H →L[ℂ] H} (ha : Positive A) :
    Tendsto (fun n => aeval A (approx f n)) atTop (𝓝 (calcOp f A)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (approx_limit f ‖A‖).cauchySeq ε hε
  exact ⟨N,fun m hm n hn => (eval_bound ha le_rfl _ _).trans_lt (hN m hm n hn)⟩

theorem calc_bound (f : C(ℝ,ℝ)) {A : H →L[ℂ] H} (ha : Positive A) {R : ℝ}
    (hr : ‖A‖ ≤ R) (p : ℝ[X]) : dist (aeval A p) (calcOp f A) ≤ dist (seg R (poly p)) (seg R f) :=
  le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (calc_limit f ha))
    (tendsto_const_nhds.dist (approx_limit f R)) (Eventually.of_forall fun _ => eval_bound ha hr p _)

theorem calc_approx (f : C(ℝ,ℝ)) {A : H →L[ℂ] H} (ha : Positive A) {R : ℝ}
    (hr : ‖A‖ ≤ R) (p : ℕ → ℝ[X])
    (hp : Tendsto (fun n => seg R (poly (p n))) atTop (𝓝 (seg R f))) :
    Tendsto (fun n => aeval A (p n)) atTop (𝓝 (calcOp f A)) :=
  tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => calc_bound f ha hr (p n))
      (tendsto_iff_dist_tendsto_zero.mp hp)

theorem calc_uniform (f : C(ℝ,ℝ)) (R : ℝ) :
    TendstoUniformlyOn (fun n (A : H →L[ℂ] H) => aeval A (approx f n)) (calcOp f) atTop
      {A | Positive A ∧ ‖A‖ ≤ R} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp (approx_limit f R) ε hε] with n hn A ha
  rw [dist_comm]
  exact (calc_bound f ha.1 ha.2 _).trans_lt hn

#check calcOp
#print axioms calcOp
#check calc_limit
#print axioms calc_limit
#check calc_bound
#print axioms calc_bound
#check calc_approx
#print axioms calc_approx
#check calc_uniform
#print axioms calc_uniform

theorem calc_tendsto (f : C(ℝ,ℝ)) {ι : Type*} {l : Filter ι} {T : ι → H →L[ℂ] H}
    {A : H →L[ℂ] H} (hA : Positive A) (hT : ∀ᶠ i in l, Positive (T i))
    (h : Tendsto T l (𝓝 A)) : Tendsto (fun i => calcOp f (T i)) l (𝓝 (calcOp f A)) := by
  have hR : ‖A‖ < ‖A‖ + 1 := lt_add_one _
  have hc := (calc_uniform (H := H) f (‖A‖+1)).continuousOn
    (Frequently.of_forall fun n => (approx f n).continuous_aeval.continuousOn)
  apply (hc A ⟨hA,hR.le⟩).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨h,hT.and ((h.norm.eventually (gt_mem_nhds hR)).mono fun _ hlt => le_of_lt hlt)⟩

theorem calc_star (f : C(ℝ,ℝ)) {A : H →L[ℂ] H} (ha : Positive A) :
    IsSelfAdjoint (calcOp f A) := by
  have h := calc_limit f ha
  exact tendsto_nhds_unique h.star (h.congr (fun n => (polynomial_star ha.1 _).star_eq.symm))

theorem calc_pow {f g : C(ℝ,ℝ)} {m : ℕ} (he : ∀ t : ℝ, 0 ≤ t → f t ^ m = g t)
    {A : H →L[ℂ] H} (ha : Positive A) : calcOp f A ^ m = calcOp g A := by
  have h := (approx_limit f ‖A‖).pow m
  have h₁ : seg ‖A‖ f ^ m = seg ‖A‖ g := by
    ext x
    exact he x x.property.1
  rw [h₁] at h
  have h₂ : Tendsto (fun n => seg ‖A‖ (poly (approx f n ^ m))) atTop (𝓝 (seg ‖A‖ g)) := by
    refine h.congr fun n => ?_
    ext x
    change (approx f n).eval (x:ℝ) ^ m = (approx f n ^ m).eval (x:ℝ)
    rw [eval_pow]
  have ht := calc_approx g ha le_rfl _ h₂
  simp only [map_pow] at ht
  exact tendsto_nhds_unique ((calc_limit f ha).pow m) ht

theorem calc_id {A : H →L[ℂ] H} (ha : Positive A) : calcOp (poly X) A = A := by
  have h := calc_bound (poly X) ha le_rfl X
  rw [aeval_X,dist_self] at h
  exact (dist_le_zero.mp h).symm

theorem calc_positive {f : C(ℝ,ℝ)} (hf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    {A : H →L[ℂ] H} (ha : Positive A) : Positive (calcOp f A) := by
  let g : C(ℝ,ℝ) := ⟨fun x => Real.sqrt (f x),f.continuous.sqrt⟩
  have h : calcOp g A ^ 2 = calcOp f A :=
    calc_pow (fun t ht => Real.sq_sqrt (hf t ht)) ha
  simpa only [← h,sq,(calc_star g ha).star_eq] using gram_positive (calcOp g A)

#check calc_tendsto
#print axioms calc_tendsto
#check calc_star
#print axioms calc_star
#check calc_pow
#print axioms calc_pow
#check calc_id
#print axioms calc_id
#check calc_positive
#print axioms calc_positive

def scalarRoot (m : ℕ) : C(ℝ,ℝ) :=
  ⟨fun t => t ^ (m:ℝ)⁻¹, Real.continuous_rpow_const (by positivity)⟩

def posRoot (m : ℕ) (A : H →L[ℂ] H) : H →L[ℂ] H := calcOp (scalarRoot m) A

theorem posRoot_positive (m : ℕ) {A : H →L[ℂ] H} (hA : Positive A) :
    Positive (posRoot m A) :=
  calc_positive (f := scalarRoot m) (fun _ ht => Real.rpow_nonneg ht _) hA

theorem posRoot_pow {m : ℕ} (hm : 0 < m) {A : H →L[ℂ] H} (hA : Positive A) :
    posRoot m A ^ m = A := by
  refine Eq.trans (calc_pow (f := scalarRoot m) (g := poly X) ?_ hA) (calc_id hA)
  intro t ht
  change (t ^ (m:ℝ)⁻¹) ^ m = X.eval t
  rw [← Real.rpow_mul_natCast ht,inv_mul_cancel₀ (by positivity),Real.rpow_one,eval_X]

theorem posRoot_unique {m : ℕ} (hm : 0 < m) {A B : H →L[ℂ] H}
    (hA : Positive A) (hB : Positive B) (he : B ^ m = A) : posRoot m A = B := by
  let f := scalarRoot m
  have h₁ : Tendsto (fun n => aeval A (approx f n)) atTop (𝓝 B) := by
    refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.mp (approx_limit f (‖B‖^m)))
    intro n
    let p := approx f n
    have h₂ : aeval B (p.comp (X^m) - X) = aeval A p - B := by
      rw [map_sub,aeval_comp,map_pow,aeval_X,he]
    rw [dist_eq_norm,← h₂,dist_eq_norm]
    apply polynomial_bound hB le_rfl _ (norm_nonneg _)
    intro t ht
    rw [eval_sub,eval_comp,eval_pow,eval_X,← Real.norm_eq_abs]
    have hh : f (t^m) = t := by
      change (t^m) ^ (m:ℝ)⁻¹ = t
      rw [← Real.rpow_natCast_mul ht.1,mul_inv_cancel₀ (by positivity),Real.rpow_one]
    have h₃ := ContinuousMap.norm_coe_le_norm (seg (‖B‖^m) (poly p) - seg (‖B‖^m) f)
      ⟨t^m,pow_nonneg ht.1 m,pow_le_pow_left₀ ht.1 ht.2 _⟩
    change ‖p.eval (t^m) - f (t^m)‖ ≤ _ at h₃
    rwa [hh] at h₃
  exact tendsto_nhds_unique (calc_limit f hA) h₁

/-- C_k(T) for k ≥ 1. -/
def Ck (k : ℕ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  posRoot (2*k) (star (T^k) * T^k)

theorem Ck_positive (k : ℕ) (T : H →L[ℂ] H) : Positive (Ck k T) :=
  posRoot_positive _ (gram_positive _)

theorem Ck_pow {k : ℕ} (hk : 0 < k) (T : H →L[ℂ] H) :
    Ck k T ^ (2*k) = star (T^k) * T^k :=
  posRoot_pow (by positivity) (gram_positive _)

theorem Ck_unique {k : ℕ} (hk : 0 < k) (T : H →L[ℂ] H) {B : H →L[ℂ] H}
    (hB : Positive B) (he : B ^ (2*k) = star (T^k) * T^k) : Ck k T = B :=
  posRoot_unique (by positivity) (gram_positive _) hB he

theorem Ck_tendsto (k : ℕ) {ι : Type*} {l : Filter ι} {T : ι → H →L[ℂ] H}
    {A : H →L[ℂ] H} (h : Tendsto T l (𝓝 A)) :
    Tendsto (fun i => Ck k (T i)) l (𝓝 (Ck k A)) :=
  calc_tendsto _ (gram_positive _) (Eventually.of_forall fun _ => gram_positive _)
    ((h.pow k).star.mul (h.pow k))

theorem Ck_continuous (k : ℕ) : Continuous (Ck (H := H) k) :=
  continuous_iff_continuousAt.mpr fun _ => Ck_tendsto k tendsto_id

#check scalarRoot
#print axioms scalarRoot
#check posRoot
#print axioms posRoot
#check posRoot_positive
#print axioms posRoot_positive
#check posRoot_pow
#print axioms posRoot_pow
#check posRoot_unique
#print axioms posRoot_unique
#check Ck
#print axioms Ck
#check Ck_positive
#print axioms Ck_positive
#check Ck_pow
#print axioms Ck_pow
#check Ck_unique
#print axioms Ck_unique
#check Ck_tendsto
#print axioms Ck_tendsto
#check Ck_continuous
#print axioms Ck_continuous

section Compression

variable (U : Submodule ℂ H) [CompleteSpace U]

omit [CompleteSpace H] in
theorem extend_mul (A B : U →L[ℂ] U) : extend U (A*B) = extend U A * extend U B := by
  apply ContinuousLinearMap.ext
  intro x
  change (A (B (U.orthogonalProjectionOnto x)) : H) =
    (A (U.orthogonalProjectionOnto (B (U.orthogonalProjectionOnto x))) : H)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

omit [CompleteSpace H] in
theorem extend_pow (A : U →L[ℂ] U) {m : ℕ} (hm : 0 < m) :
    extend U (A^m) = extend U A ^ m := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [pow_succ,pow_succ,extend_mul,ih]

theorem extend_star (A : U →L[ℂ] U) : star (extend U A) = extend U (star A) := by
  rw [star_eq_adjoint,extend,adjoint_comp,adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

theorem positive_extend {A : U →L[ℂ] U} (ha : Positive A) : Positive (extend U A) := by
  refine ⟨by rw [IsSelfAdjoint,extend_star,ha.1.star_eq],fun x => ?_⟩
  change 0 ≤ (⟪x,U.subtypeL (A (U.orthogonalProjectionOnto x))⟫_ℂ).re
  rw [← U.adjoint_orthogonalProjectionOnto,adjoint_inner_right]
  exact ha.2 _

theorem Ck_extend {k : ℕ} (hk : 0 < k) (T : U →L[ℂ] U) :
    Ck k (extend U T) = extend U (Ck k T) := by
  apply Ck_unique hk _ (positive_extend U (Ck_positive _ _))
  rw [← extend_pow U _ (show 0 < 2*k by positivity),Ck_pow hk,extend_mul,
    ← extend_pow U _ hk,extend_star]

/-- Includes every finite orthogonal compression, even rank zero. -/
theorem Ck_compression {k : ℕ} (hk : 0 < k) (T : H →L[ℂ] H) :
    Ck k (U.starProjection * T * U.starProjection) =
      extend U (Ck k (compress U T)) :=
  Ck_extend U hk (compress U T)

theorem Ck_finite (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    {k : ℕ} (hk : 0 < k) (T : H →L[ℂ] H) :
    Ck k (V.starProjection * T * V.starProjection) =
      extend V (Ck k (compress V T)) := Ck_compression V hk T

end Compression

#check extend_mul
#print axioms extend_mul
#check extend_pow
#print axioms extend_pow
#check extend_star
#print axioms extend_star
#check positive_extend
#print axioms positive_extend
#check Ck_extend
#print axioms Ck_extend
#check Ck_compression
#print axioms Ck_compression
#check Ck_finite
#print axioms Ck_finite

theorem calc_compact {A : H →L[ℂ] H} (ha : Positive A) (hc : IsCompactOperator A)
    {f : C(ℝ,ℝ)} (hf : f 0 = 0) : IsCompactOperator (calcOp f A) := by
  let z : Set.Icc 0 ‖A‖ := ⟨0,le_rfl,norm_nonneg _⟩
  have h₀ : Tendsto (fun n => (approx f n).eval 0) atTop (𝓝 0) := by
    have h := (continuous_eval_const z).tendsto (seg ‖A‖ f) |>.comp (approx_limit f ‖A‖)
    change Tendsto _ _ (𝓝 (f 0)) at h
    rw [hf] at h
    exact h
  have h := (calc_limit f ha).sub (h₀.smul_const (1 : H →L[ℂ] H))
  rw [zero_smul,sub_zero] at h
  apply isCompactOperator_of_tendsto h
  refine Eventually.of_forall fun n => ?_
  let p := approx f n
  have hd : X ∣ p - C (p.eval 0) := by
    simpa using (dvd_iff_isRoot.mpr (show IsRoot (p-C (p.eval 0)) 0 by simp [IsRoot]))
  obtain ⟨q,hq⟩ := hd
  have he := congrArg (aeval A) hq
  rw [map_sub,aeval_C,Algebra.algebraMap_eq_smul_one,map_mul,aeval_X] at he
  change IsCompactOperator (aeval A p - p.eval 0 • (1 : H →L[ℂ] H))
  rw [he]
  exact hc.comp_clm (aeval A q)

theorem Ck_compact {k : ℕ} (hk : 0 < k) {T : H →L[ℂ] H} (hc : IsCompactOperator T) :
    IsCompactOperator (Ck k T) := by
  have hp : IsCompactOperator (T^k) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ']
    exact hc.comp_clm (T^m)
  exact calc_compact (gram_positive (T^k)) (hp.clm_comp (star (T^k))) (f := scalarRoot (2*k))
    (Real.zero_rpow (by positivity))

#check calc_compact
#print axioms calc_compact
#check Ck_compact
#print axioms Ck_compact

theorem calc_norm_le {A : H →L[ℂ] H} (ha : Positive A) {f : C(ℝ,ℝ)} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ x ∈ Set.Icc 0 ‖A‖, |f x| ≤ b) : ‖calcOp f A‖ ≤ b := by
  have h := calc_bound f ha le_rfl 0
  have hz : seg ‖A‖ (poly 0) = 0 := by ext x; simp [seg,poly]
  rw [map_zero,dist_zero_left,hz,dist_zero_left] at h
  refine h.trans ((ContinuousMap.norm_le _ hb).mpr fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hf _ x.property

theorem norm_Ck_le {k : ℕ} (hk : 0 < k) (T : H →L[ℂ] H) : ‖Ck k T‖ ≤ ‖T‖ := by
  refine calc_norm_le (gram_positive (T^k)) (f := scalarRoot (2*k)) (norm_nonneg _) ?_
  intro x hx
  have hm : 0 < ((↑(2*k) : ℝ)) := by positivity
  change |x ^ ((↑(2*k):ℝ)⁻¹)| ≤ _
  rw [abs_of_nonneg (Real.rpow_nonneg hx.1 _),Real.rpow_inv_le_iff_of_pos hx.1
    (norm_nonneg _) hm,Real.rpow_natCast]
  refine hx.2.trans ?_
  refine le_trans (norm_adjoint_comp_self (T^k)).le ?_
  rw [mul_comm 2 k,pow_mul,sq]
  exact mul_self_le_mul_self (norm_nonneg _) (norm_pow_le' T hk)

theorem Ck_energy {k : ℕ} (hk : 0 < k) (T : H →L[ℂ] H) (x : H) :
    ‖(Ck k T ^ k) x‖ = ‖(T^k) x‖ := by
  have he : star (Ck k T ^ k) * (Ck k T ^ k) = star (T^k) * T^k := by
    rw [star_pow,(Ck_positive k T).1.star_eq,← pow_add,← two_mul,Ck_pow hk]
  rw [apply_norm_eq_sqrt_inner_adjoint_left,apply_norm_eq_sqrt_inner_adjoint_left (T^k)]
  exact congrArg (fun A : H →L[ℂ] H => Real.sqrt (⟪A x,x⟫_ℂ).re) he

#check calc_norm_le
#print axioms calc_norm_le
#check norm_Ck_le
#print axioms norm_Ck_le
#check Ck_energy
#print axioms Ck_energy

end HilbertPolya.Spectral.PowerRoot
