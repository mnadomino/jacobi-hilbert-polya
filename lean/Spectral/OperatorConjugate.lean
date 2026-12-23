import Spectral.OperatorFredholm
import Spectral.OperatorOpposite

/-! Coefficient conjugation, generator domains and totality in paper/quotient.tex §2.4. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HilbertPolya.Spectral.Translation.OperatorConjugate
open Compression OperatorRoots OperatorAdjoint Arithmetic

private def e : DiskSeq := beurling_K.choose
private theorem e_mem : e ∈ diskOrbit Theta.K := beurling_K.choose_spec.1
private theorem e_inner : DiskInner e := beurling_K.choose_spec.2.1
private theorem e_span : shiftSpan e = diskOrbit Theta.K := beurling_K.choose_spec.2.2
private theorem e_norm : ‖e‖ = 1 := e_inner.1 0

private abbrev P := model.starProjection

private theorem P_mem (x : DiskSeq) : P x ∈ model := model.starProjection_apply_mem x

private theorem P_of_mem {x : DiskSeq} (hx : x ∈ model) : P x = x :=
  model.starProjection_mem_subspace_eq_self ⟨x,hx⟩

private theorem P_zero {x : DiskSeq} (hx : x ∈ diskOrbit Theta.K) : P x = 0 := by
  apply Submodule.eq_starProjection_of_mem_orthogonal model.zero_mem
  rw [sub_zero]
  exact (diskOrbit Theta.K).le_orthogonal_orthogonal hx

private theorem perp {x : DiskSeq} (h : ∀ n, inner ℂ x (powersOfShift e n) = 0) :
    x ∈ model := by
  have hl : shiftSpan e ≤ (innerSL ℂ x).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (innerSL ℂ x).isClosed_ker
    rintro _ ⟨n,rfl⟩
    exact h n
  rw [e_span] at hl
  exact ((diskOrbit Theta.K).mem_orthogonal' x).mpr fun _ hy => hl hy

private theorem wander {x : DiskSeq} (hx : x ∈ diskOrbit Theta.K) :
    inner ℂ e (diskShift x) = 0 := by
  have hl : shiftSpan e ≤ ((innerSL ℂ e).comp diskShift.toContinuousLinearMap).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((innerSL ℂ e).comp diskShift.toContinuousLinearMap).isClosed_ker
    rintro _ ⟨n,rfl⟩
    change inner ℂ e (diskShift (powersOfShift e n)) = 0
    rw [← powersOfShift_succ]
    exact e_inner.2 (Nat.zero_ne_add_one n)
  rw [e_span] at hl
  exact hl hx

private theorem defect (x : DiskSeq) :
    diskShift (P x) = P (diskShift x) + inner ℂ e (diskShift x) • e := by
  let y := diskShift (P x) - inner ℂ e (diskShift x) • e
  have hw := wander (residual x)
  change inner ℂ e (diskShift (x - P x)) = 0 at hw
  rw [map_sub,inner_sub_right,sub_eq_zero] at hw
  have hm : y ∈ model := by
    apply perp
    intro n
    apply inner_eq_zero_symm.mpr
    unfold y
    cases n with
    | zero =>
      change inner ℂ e _ = 0
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,e_norm,hw]
      simp
    | succ n =>
      have hn : inner ℂ (powersOfShift e (n+1)) e = 0 := e_inner.2 (Nat.succ_ne_zero n)
      rw [inner_sub_right,inner_smul_right,hn,mul_zero,sub_zero,powersOfShift_succ,
        diskShift.inner_map_map]
      exact P_mem x _ (e_span ▸ powersOfShift_mem e n)
  have hs := P_zero (diskShift_mem_orbit (residual x))
  change P (diskShift (x - P x)) = 0 at hs
  rw [map_sub,map_sub,sub_eq_zero] at hs
  have hy := P_of_mem hm
  unfold y at hy
  rw [map_sub,map_smul,P_zero e_mem,smul_zero,sub_zero,← hs] at hy
  exact sub_eq_iff_eq_add.mp hy.symm

private theorem energy (x : DiskSeq) :
    ‖inner ℂ (diskShift x) e‖^2 + ‖P (diskShift x)‖^2 = ‖P x‖^2 := by
  have he := congrArg (fun y : DiskSeq => ‖y‖^2) (defect x)
  have ho : inner ℂ (P (diskShift x)) e = 0 :=
    inner_eq_zero_symm.mp (P_mem _ _ e_mem)
  rw [diskShift.norm_map,norm_add_sq (𝕜 := ℂ),inner_smul_right,ho,mul_zero,
    norm_smul,e_norm,mul_one, norm_inner_symm] at he
  simpa [add_comm] using he.symm

private def coeff (x : DiskSeq) (n : ℕ) := inner ℂ (powersOfShift x (n+1)) e

private theorem telescope (x : DiskSeq) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖coeff x i‖^2) + ‖P (powersOfShift x n)‖^2 = ‖P x‖^2 := by
  induction n with
  | zero => simp [powersOfShift]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, coeff, powersOfShift_succ, energy, ih]

private theorem partial_le (x : DiskSeq) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖coeff x i‖^2) ≤ ‖P x‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (telescope x n)

private def hankel (x : DiskSeq) : DiskSeq :=
  ⟨coeff x, memℓp_gen (by
    simpa using summable_of_sum_range_le (fun i => sq_nonneg _) (partial_le x))⟩

private theorem hankel_le (x : DiskSeq) : ‖hankel x‖ ≤ ‖P x‖ := by
  have h : HasSum (fun i => ‖coeff x i‖^2) (‖hankel x‖^2) := by
    simpa [hankel] using lp.hasSum_norm (by norm_num) (hankel x)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_of_tendsto h.tendsto_sum_nat (Eventually.of_forall (partial_le x)))

private theorem P_le (x : DiskSeq) : ‖P x‖ ≤ ‖x‖ := model.norm_starProjection_apply_le _

private def H : DiskSeq →L⋆[ℂ] DiskSeq := by
  let f : DiskSeq →ₗ⋆[ℂ] DiskSeq := {
    toFun := hankel
    map_add' := by
      intro x y
      apply lp.ext
      funext n
      change coeff (x+y) n = coeff x n + coeff y n
      have h (i : ℕ) : powersOfShift (x+y) i = powersOfShift x i + powersOfShift y i := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [powersOfShift_succ,ih,map_add]
      rw [coeff, h, inner_add_left]
      rfl
    map_smul' := by
      intro c x
      apply lp.ext
      funext n
      change coeff (c • x) n = conj c * coeff x n
      have h (i : ℕ) : powersOfShift (c • x) i = c • powersOfShift x i := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [powersOfShift_succ,ih,map_smul]
      rw [coeff,h,inner_smul_left]
      rfl }
  exact f.mkContinuous 1 fun x => by rw [one_mul]; exact (hankel_le x).trans (P_le x)

private theorem H_apply (x : DiskSeq) (n : ℕ) :
    H x n = inner ℂ (powersOfShift x (n+1)) e := rfl

private def delta (n : ℕ) : DiskSeq := lp.single 2 n 1

private theorem shift_delta (n : ℕ) : diskShift (delta n) = delta (n+1) := by
  apply lp.ext
  funext m
  cases m with
  | zero => simp [diskShift_zero, delta]
  | succ m =>
    rw [diskShift_succ]
    simp [delta, Pi.single_apply]

private theorem delta_inner (n : ℕ) (f : DiskSeq) : inner ℂ (delta n) f = f n := by
  simp [delta, lp.inner_single_left, RCLike.inner_apply]

private theorem shift_pow_delta (n m : ℕ) : powersOfShift (delta n) m = delta (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [powersOfShift_succ, ih, shift_delta, Nat.add_assoc]

private theorem extend {s : Set DiskSeq} (hc : IsClosed s) (h0 : (0 : DiskSeq) ∈ s)
    (ha : ∀ x y, x ∈ s → y ∈ s → x+y ∈ s)
    (hs : ∀ (c : ℂ) x, x ∈ s → c • x ∈ s) (hd : ∀ n, delta n ∈ s)
    (x : DiskSeq) : x ∈ s := by
  let M : Submodule ℂ DiskSeq := ⟨⟨⟨s,ha _ _⟩,h0⟩,fun c {_} => hs c _⟩
  apply hc.mem_of_tendsto (lp.hasSum_single (by norm_num) x)
  refine Eventually.of_forall fun t => M.sum_mem fun i _ => ?_
  have he : lp.single 2 i (x i) = x i • delta i := by
    apply lp.ext
    funext j
    simp [delta, Pi.single_apply]
  rw [he]
  exact hs _ _ (hd i)

private theorem symmetric (M : DiskSeq →L[ℂ] DiskSeq)
    (hm : ∀ i j, inner ℂ (M (delta i)) (H (delta j)) = inner ℂ (M (delta j)) (H (delta i)))
    (x y : DiskSeq) : inner ℂ (M x) (H y) = inner ℂ (M y) (H x) := by
  have step (a : DiskSeq) (h : ∀ i, inner ℂ (M (delta i)) (H a) =
      inner ℂ (M a) (H (delta i))) (b : DiskSeq) :
      inner ℂ (M b) (H a) = inner ℂ (M a) (H b) := by
    refine extend (s := {t | inner ℂ (M t) (H a) = inner ℂ (M a) (H t)})
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_ ?_ h b
    · simp
    · intro f g hf hg
      simp only [mem_ofPred_eq] at *
      rw [map_add,map_add,inner_add_left,inner_add_right,hf,hg]
    · intro c f hf
      simp only [mem_ofPred_eq] at *
      rw [map_smul,map_smulₛₗ,inner_smul_left,inner_smul_right,hf]
  exact step y (fun i => (step (delta i) (fun j => hm j i) y).symm) x

private theorem H_symm (x y : DiskSeq) : inner ℂ x (H y) = inner ℂ y (H x) := by
  refine symmetric (ContinuousLinearMap.id ℂ DiskSeq) ?_ x y
  intro i j
  simp only [ContinuousLinearMap.id_apply,delta_inner,H_apply,shift_pow_delta]
  rw [show j+(i+1) = i+(j+1) by omega]

private theorem H_zero {x : DiskSeq} (hx : x ∈ diskOrbit Theta.K) : H x = 0 := by
  have h (n : ℕ) : powersOfShift x n ∈ diskOrbit Theta.K := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [powersOfShift_succ]; exact diskShift_mem_orbit ih
  apply lp.ext
  funext n
  rw [H_apply,powersOfShift_succ]
  exact inner_eq_zero_symm.mp (wander (h n))

private theorem H_mem (x : DiskSeq) : H x ∈ model := by
  intro y hy
  rw [H_symm,H_zero hy,inner_zero_right]

private theorem H_norm (n : ℕ) : ‖H (delta n)‖^2 = ‖P (delta n)‖^2 := by
  have hsum : HasSum (fun i => ‖e i‖^2) (1 : ℝ) := by
    simpa [e_norm] using lp.hasSum_norm (by norm_num) e
  have ht : ‖H (delta n)‖^2 = 1 - ∑ i ∈ Finset.range (n+1), ‖e i‖^2 := by
    have ht' : HasSum (fun i => ‖H (delta n) i‖^2) (‖H (delta n)‖^2) := by
      simpa using lp.hasSum_norm (by norm_num) (H (delta n))
    have hu (i : ℕ) : H (delta n) i = e (i + (n+1)) := by
      rw [H_apply,shift_pow_delta,delta_inner,show n+(i+1) = i+(n+1) by omega]
    simp only [hu] at ht'
    exact ht'.unique ((hasSum_nat_add_iff' (n+1)).mpr hsum)
  refine le_antisymm (pow_le_pow_left₀ (norm_nonneg _) (hankel_le (delta n)) _) ?_
  rw [ht]
  clear ht
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have ho : inner ℂ (P (delta 0)) e = 0 :=
      inner_eq_zero_symm.mp (P_mem _ _ e_mem)
    have ha := norm_inner_le_norm (𝕜 := ℂ) (delta 0 - P (delta 0)) e
    rw [inner_sub_left,ho,sub_zero,delta_inner,e_norm,mul_one] at ha
    have hb := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (delta 0 - P (delta 0)) (P (delta 0))
      (Submodule.starProjection_inner_eq_zero _ _ (P_mem (delta 0)))
    rw [sub_add_cancel,show ‖delta 0‖ = 1 by simp [delta]] at hb
    linarith [pow_le_pow_left₀ (norm_nonneg _) ha 2]
  | succ n ih =>
    have h := energy (delta n)
    rw [shift_delta,delta_inner] at h
    rw [Finset.sum_range_succ]
    linarith

private theorem H_square (x : DiskSeq) : H (H x) = P x := by
  refine extend (s := {t | H (H t) = P t}) (isClosed_eq (by fun_prop) (by fun_prop))
    ?_ ?_ ?_ ?_ x
  · simp
  · intro a b ha hb
    simp only [mem_ofPred_eq] at *
    rw [map_add,map_add,map_add,ha,hb]
  · intro c a ha
    simp only [mem_ofPred_eq] at *
    rw [map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply,map_smul,ha]
  · intro n
    let a := delta n
    have h : ‖H a‖^2 = ‖P a‖^2 := H_norm n
    have hle : ‖H (H a)‖ ≤ ‖H a‖ := (hankel_le _).trans (P_le _)
    have he : inner ℂ (P a) (H (H a)) = inner ℂ (H a) (H a) := by
      rw [H_symm]
      have hr := H_zero (residual a)
      change H (a - P a) = 0 at hr
      rw [map_sub,sub_eq_zero] at hr
      rw [← hr]
    change H (H a) = P a
    apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hn := norm_sub_sq (𝕜 := ℂ) (P a) (H (H a))
    rw [he,inner_self_eq_norm_sq] at hn
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, norm_nonneg (P a - H (H a))]

/-- Conjugation on the actual coefficient model, with n-th coefficient
equal to the inner product of the (n+1)-st shift with the wandering vector. -/
def modelJ : model →L⋆[ℂ] model :=
  (H.comp model.subtypeL).codRestrict model (fun x => H_mem x.val)

theorem modelJ_involutive (x : model) : modelJ (modelJ x) = x :=
  Subtype.ext ((H_square x.val).trans (P_of_mem x.property))

theorem modelJ_norm (x : model) : ‖modelJ x‖ = ‖x‖ := by
  have h (z : model) : ‖modelJ z‖ ≤ ‖z‖ := (hankel_le z.val).trans (P_le _)
  exact le_antisymm (h x) ((congrArg norm (modelJ_involutive x)).ge.trans (h (modelJ x)))

theorem modelJ_onto : Function.Surjective modelJ := fun x => ⟨modelJ x,modelJ_involutive x⟩

#check modelJ
#print axioms modelJ
#check modelJ_norm
#print axioms modelJ_norm
#check modelJ_involutive
#print axioms modelJ_involutive
#check modelJ_onto
#print axioms modelJ_onto

private theorem mult_symm {h : ℂ → ℂ} {M : ℝ} (hh : Symbol h M) (x y : DiskSeq) :
    inner ℂ (hh.mult x) (H y) = inner ℂ (hh.mult y) (H x) := by
  refine symmetric hh.mult ?_ x y
  intro i j
  rw [H_symm, H_symm (hh.mult (delta j)), delta_inner, delta_inner, H_apply, H_apply]
  congr 1
  apply diskEval_ext
  intro z hz
  have hw := norm_stripB_lt_one z hz
  have hd (n : ℕ) : diskEval (delta n) (stripB z) =
      stripB z ^ n * diskEval (delta 0) (stripB z) := by
    simpa only [shift_pow_delta, zero_add] using diskEval_powersOfShift (delta 0) n hw
  rw [diskEval_powersOfShift _ _ hw, diskEval_powersOfShift _ _ hw,
    hh.eval_mult_strip _ hz, hh.eval_mult_strip _ hz, hd, hd j, pow_succ, pow_succ]
  ring

theorem modelJ_adjoint {h : ℂ → ℂ} {M : ℝ} (hh : Symbol h M) (x : model) :
    ContinuousLinearMap.adjoint hh.L (modelJ x) = modelJ (hh.L x) := by
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hs (a b : model) : inner ℂ a (modelJ b) = inner ℂ b (modelJ a) :=
    H_symm a.val b.val
  rw [hs y, hh.L_apply, hh.L_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact mult_symm hh y.val x.val

abbrev Space := Y Theta.K

/-- The conjugate-linear involution on the original quotient. -/
def J : Space →L⋆[ℂ] Space :=
  Compression.unitary.symm.toLinearIsometry.toContinuousLinearMap.comp
    (modelJ.comp Compression.unitary.toLinearIsometry.toContinuousLinearMap)

theorem unitary_J (x : Space) :
    Compression.unitary (J x) = modelJ (Compression.unitary x) :=
  Compression.unitary.apply_symm_apply _

theorem J_norm (x : Space) : ‖J x‖ = ‖x‖ := by
  rw [← Compression.unitary.norm_map (J x), unitary_J, modelJ_norm, LinearIsometryEquiv.norm_map]

theorem J_involutive (x : Space) : J (J x) = x := by
  apply Compression.unitary.injective
  rw [unitary_J,unitary_J,modelJ_involutive]

theorem J_onto : Function.Surjective J := fun x => ⟨J x,J_involutive x⟩

theorem J_symm (x y : Space) : inner ℂ x (J y) = inner ℂ y (J x) := by
  rw [← Compression.unitary.inner_map_map, ← Compression.unitary.inner_map_map y,
    unitary_J,unitary_J]
  exact H_symm (Compression.unitary x).val (Compression.unitary y).val

theorem J_inner (x y : Space) : inner ℂ (J x) (J y) = inner ℂ y x := by
  rw [J_symm,J_involutive]

theorem adjoint_D {w : ℂ} (hw : 1 < w.im) (x : Space) :
    ContinuousLinearMap.adjoint (D Theta.K w hw) (J x) = J (D Theta.K w hw x) := by
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← Compression.unitary.inner_map_map, ← Compression.unitary.inner_map_map y,
    unitary_D, unitary_J, unitary_J, unitary_D, ← modelJ_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

#check modelJ_adjoint
#print axioms modelJ_adjoint
#check J
#print axioms J
#check unitary_J
#print axioms unitary_J
#check J_norm
#print axioms J_norm
#check J_involutive
#print axioms J_involutive
#check J_onto
#print axioms J_onto
#check J_symm
#print axioms J_symm
#check J_inner
#print axioms J_inner
#check adjoint_D
#print axioms adjoint_D

private def w : ℂ := 2 * Complex.I
private theorem hw : 1 < w.im := by norm_num [w]
private abbrev R := D Theta.K w hw

private theorem resolvent_pair (a b u : Space) :
    inner ℂ (J (R (b - w • a))) u =
      inner ℂ (J b) (R u) - w * inner ℂ (J a) (R u) := by
  unfold R
  rw [← adjoint_D hw, ContinuousLinearMap.adjoint_inner_left, map_sub, map_smulₛₗ,
    inner_sub_left,inner_smul_left,starRingEnd_self_apply]

private theorem graph_iff (a b : Space) :
    (∀ z : domain Theta.K, inner ℂ (J b) z.val = inner ℂ (J a) (G Theta.K z)) ↔
      R (b - w • a) = a := by
  constructor
  · intro h
    apply (show Function.Involutive J from J_involutive).injective
    refine ext_inner_right ℂ fun u => ?_
    rw [resolvent_pair, h ⟨R u,D_mem_domain hw u⟩, ← inner_smul_right, ← inner_sub_right]
    exact congrArg (inner ℂ (J a)) (G_D hw u)
  · intro h z
    have he := resolvent_pair a b (G Theta.K z - w • z.val)
    have hz : R (G Theta.K z - w • z.val) = z.val := D_G hw z
    rw [h,hz,inner_sub_right,inner_smul_right (𝕜 := ℂ) (J a) z.val w] at he
    exact (sub_left_inj.mp he).symm

theorem J_mem_adjoint (x : domain Theta.K) :
    J x.val ∈ (generator Theta.K).adjoint.domain :=
  LinearPMap.mem_adjoint_domain_of_exists _ ⟨J (G Theta.K x),
    (graph_iff x.val (G Theta.K x)).mpr (D_G hw x)⟩

theorem adjoint_J (x : domain Theta.K) :
    (generator Theta.K).adjoint ⟨J x.val,J_mem_adjoint x⟩ = J (G Theta.K x) :=
  LinearPMap.adjoint_apply_eq (generator_dense _) _
    ((graph_iff x.val (G Theta.K x)).mpr (D_G hw x))

private theorem dual_resolvent (y : (generator Theta.K).adjoint.domain) :
    R (J ((generator Theta.K).adjoint y) - w • J y.val) = J y.val := by
  apply (graph_iff _ _).mp
  intro z
  rw [J_involutive,J_involutive]
  exact LinearPMap.adjoint_isFormalAdjoint (generator_dense _) y z

theorem J_mem_domain (y : (generator Theta.K).adjoint.domain) :
    J y.val ∈ domain Theta.K :=
  (dual_resolvent y) ▸ D_mem_domain hw (J ((generator Theta.K).adjoint y) - w • J y.val)

theorem G_J (y : (generator Theta.K).adjoint.domain) :
    G Theta.K ⟨J y.val,J_mem_domain y⟩ = J ((generator Theta.K).adjoint y) := by
  have h := adjoint_J (⟨J y.val,J_mem_domain y⟩ : domain Theta.K)
  have he : (⟨J (J y.val), J_mem_adjoint ⟨J y.val,J_mem_domain y⟩⟩ :
      (generator Theta.K).adjoint.domain) = y := Subtype.ext (J_involutive _)
  exact (J_involutive _).symm.trans (congrArg J (h.symm.trans (congrArg _ he)))

theorem domain_iff (x : Space) :
    J x ∈ (generator Theta.K).adjoint.domain ↔ x ∈ domain Theta.K := by
  constructor
  · intro hx
    have h := J_mem_domain ⟨J x,hx⟩
    exact (J_involutive x) ▸ h
  · intro hx
    exact J_mem_adjoint ⟨x,hx⟩

variable {s : ℂ} (hs : s ∈ XiZeros) {j : ℕ} (hj : j < XiOrder s)

theorem primal_mem : J (k hs hj) ∈ domain Theta.K :=
  J_mem_domain ⟨k hs hj,k_mem_adjoint_domain hs hj⟩

theorem primal_chain :
    shift s ⟨J (k hs hj),primal_mem hs hj⟩ =
      (j:ℂ) • J (k hs ((Nat.sub_le j 1).trans_lt hj)) := by
  have h := G_J ⟨k hs hj,k_mem_adjoint_domain hs hj⟩
  change G Theta.K ⟨J (k hs hj),primal_mem hs hj⟩ = _ at h
  change G Theta.K ⟨J (k hs hj),primal_mem hs hj⟩ - s • J (k hs hj) = _
  rw [h, adjoint_k, map_add, map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply,
    Complex.conj_natCast]
  abel

theorem primal_rootAt : J (k hs hj) ∈ rootAt s (j+1) := by
  induction j with
  | zero =>
    refine (mem_rootAt_succ _ _ _).mpr ⟨primal_mem hs hj,?_⟩
    rw [primal_chain, Nat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  | succ j ih =>
    refine (mem_rootAt_succ _ _ _).mpr ⟨primal_mem hs hj,?_⟩
    rw [primal_chain]
    exact Submodule.smul_mem _ _ (ih (Nat.lt_of_succ_lt hj))

theorem primal_rootSpace : J (k hs hj) ∈ rootSpace s :=
  Submodule.mem_iSup_of_mem (j+1) (primal_rootAt hs hj)

#check J_mem_adjoint
#print axioms J_mem_adjoint
#check adjoint_J
#print axioms adjoint_J
#check J_mem_domain
#print axioms J_mem_domain
#check G_J
#print axioms G_J
#check domain_iff
#print axioms domain_iff
#check primal_mem
#print axioms primal_mem
#check primal_chain
#print axioms primal_chain
#check primal_rootAt
#print axioms primal_rootAt
#check primal_rootSpace
#print axioms primal_rootSpace

theorem primal_independent :
    LinearIndependent ℂ (fun i : Fin (XiOrder s) => J (k hs i.isLt)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have h := congrArg J hc
  simp only [map_sum, map_smulₛₗ, J_involutive, map_zero] at h
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
    ((Fintype.linearIndependent_iff.mp (k_linearIndependent hs)) (fun j => conj (c j)) h i)

theorem primal_span :
    Submodule.span ℂ (range (fun i : Fin (XiOrder s) => J (k hs i.isLt))) = rootSpace s := by
  have := rootSpace_finite s
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact primal_rootSpace hs i.isLt
  · rw [finrank_span_eq_card (primal_independent hs), Fintype.card_fin,
      OperatorLower.rootSpace_finrank (OperatorLower.indexZero hw) hs]

/-- The primal chains themselves are total in the original quotient norm. -/
theorem primal_total :
    (Submodule.span ℂ {v : Space | ∃ (s : ℂ) (hs : s ∈ XiZeros)
      (j : ℕ) (hj : j < XiOrder s), v = J (k hs hj)}).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ {v : Space | ∃ (s : ℂ) (hs : s ∈ XiZeros)
      (j : ℕ) (hj : j < XiOrder s), v = J (k hs hj)}).topologicalClosure
  have h : (⊤ : Submodule ℂ Space) ≤ M.comap J.toLinearMap := by
    rw [← k_total]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage J.continuous)
    rintro _ ⟨s,hs,j,hj,rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s,hs,j,hj,rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := J_onto x
  exact h (show y ∈ (⊤ : Submodule ℂ Space) from Submodule.mem_top)

theorem rootSpace_total :
    (⨆ s : XiZeros, rootSpace s.val).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← primal_total]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,j,hj,rfl⟩
  exact Submodule.mem_iSup_of_mem (⟨s,hs⟩ : XiZeros) (primal_rootSpace hs hj)

#check primal_independent
#print axioms primal_independent
#check primal_span
#print axioms primal_span
#check primal_total
#print axioms primal_total
#check rootSpace_total
#print axioms rootSpace_total

/- Projection of both total families for the even part in §2.5. -/
open OperatorOpposite

abbrev Even := evenPart Theta.reflect_K

def evenProjection : Space →L[ℂ] Even :=
  ((2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ Space + rho)).codRestrict Even fun x => by
    apply (mem_evenPart Theta.reflect_K _).mpr
    change rho ((2 : ℂ)⁻¹ • (x + rho x)) = (2 : ℂ)⁻¹ • (x + rho x)
    rw [map_smul,map_add,rho_twice,add_comm]

theorem evenProjection_val (x : Space) :
    (evenProjection x).val = (2 : ℂ)⁻¹ • (x + rho x) := rfl

theorem evenProjection_fix (x : Even) : evenProjection x.val = x := by
  apply Subtype.ext
  have hx : rho x.val = x.val := (mem_evenPart Theta.reflect_K _).mp x.property
  rw [evenProjection_val,hx,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem evenProjection_inner (x : Space) (y : Even) :
    inner ℂ (evenProjection x) y = inner ℂ x y.val := by
  have hy : rho y.val = y.val := (mem_evenPart Theta.reflect_K _).mp y.property
  have he : inner ℂ (rho x) (rho y.val) = inner ℂ x y.val :=
    (reflection Theta.reflect_K).inner_map_map x y.val
  rw [hy] at he
  change inner ℂ (evenProjection x).val y.val = _
  rw [evenProjection_val,inner_smul_left (𝕜 := ℂ) (x + rho x) y.val ((2 : ℂ)⁻¹),
    inner_add_left,he,map_inv₀,map_ofNat,← two_mul,inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem even_total {S : Set Space} {T : Set Even}
    (h : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (f : ∀ x ∈ S, evenProjection x ∈ T) :
    (Submodule.span ℂ T).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ T).topologicalClosure
  have hl : (⊤ : Submodule ℂ Space) ≤ M.comap evenProjection.toLinearMap := by
    rw [← h]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage evenProjection.continuous)
    exact fun x hx => Submodule.le_topologicalClosure _ (Submodule.subset_span (f x hx))
  apply top_unique
  intro x _
  have hx : evenProjection x.val ∈ M := hl (show x.val ∈ (⊤ : Submodule ℂ Space)
    from Submodule.mem_top)
  rwa [evenProjection_fix] at hx

theorem even_adjoint_total :
    (Submodule.span ℂ {v : Even | ∃ (s : ℂ) (hs : s ∈ XiZeros)
      (j : ℕ) (hj : j < XiOrder s), v = evenProjection (k hs hj)}).topologicalClosure = ⊤ := by
  apply even_total k_total
  rintro _ ⟨s,hs,j,hj,rfl⟩
  exact ⟨s,hs,j,hj,rfl⟩

theorem even_primal_total :
    (Submodule.span ℂ {v : Even | ∃ s ∈ XiZeros,
      v.val ∈ rootSpace s ⊔ rootSpace (-s)}).topologicalClosure = ⊤ := by
  apply even_total primal_total
  rintro _ ⟨s,hs,j,hj,rfl⟩
  refine ⟨s,hs,?_⟩
  have hx := primal_rootSpace hs hj
  rw [evenProjection_val]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.mem_sup_left hx)
    (Submodule.mem_sup_right ((reflect_rootSpace_iff _ _).mpr hx)))

#check evenProjection
#print axioms evenProjection
#check evenProjection_val
#print axioms evenProjection_val
#check evenProjection_fix
#print axioms evenProjection_fix
#check evenProjection_inner
#print axioms evenProjection_inner
#check even_adjoint_total
#print axioms even_adjoint_total
#check even_primal_total
#print axioms even_primal_total

end HilbertPolya.Spectral.Translation.OperatorConjugate
