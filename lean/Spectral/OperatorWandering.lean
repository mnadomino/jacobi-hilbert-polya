import Spectral.OperatorShift

/-! Beurling's invariant subspace statement in the normalized disk coefficient model.
The inner multiplier is synthesized from successive shifts of a wandering vector.
No circle boundary representation is used. -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ComplexConjugate

namespace HilbertPolya.Spectral.Translation

def powersOfShift (a : DiskSeq) (n : ℕ) : DiskSeq := diskShift^[n] a

theorem powersOfShift_succ (a : DiskSeq) (n : ℕ) :
    powersOfShift a (n+1) = diskShift (powersOfShift a n) :=
  Function.iterate_succ_apply' _ _ _

def shiftSpan (a : DiskSeq) : Submodule ℂ DiskSeq :=
  (Submodule.span ℂ (range (powersOfShift a))).topologicalClosure

theorem powersOfShift_mem (a : DiskSeq) (n : ℕ) : powersOfShift a n ∈ shiftSpan a :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self _))

theorem shiftSpan_closed (a : DiskSeq) : IsClosed (shiftSpan a : Set DiskSeq) :=
  Submodule.isClosed_topologicalClosure _

theorem shiftSpan_le {M : Submodule ℂ DiskSeq} (hc : IsClosed (M : Set DiskSeq))
    (hs : ∀ a ∈ M, diskShift a ∈ M) {e : DiskSeq} (he : e ∈ M) : shiftSpan e ≤ M := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨n,rfl⟩
  induction n with
  | zero => exact he
  | succ n ih => rw [powersOfShift_succ]; exact hs _ ih

theorem diskEval_powersOfShift (a : DiskSeq) (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (powersOfShift a n) w = w^n * diskEval a w := by
  induction n with
  | zero => simp [powersOfShift]
  | succ n ih => rw [powersOfShift_succ, diskEval_shift _ hw, ih, pow_succ', mul_assoc]

/-- Evaluation on the full open disk. The first argument of the inner product
is conjugate linear. -/
private def evalVec (w : ℂ) (hw : ‖w‖ < 1) : DiskSeq := by
  refine ⟨fun n => conj (w^n), memℓp_gen ?_⟩
  have hr := summable_geometric_of_lt_one (sq_nonneg ‖w‖)
    (show ‖w‖ ^ 2 < 1 by nlinarith [norm_nonneg w])
  simpa [norm_pow, ← pow_mul, Nat.mul_comm] using hr

def diskEvalCLM (w : ℂ) (hw : ‖w‖ < 1) : DiskSeq →L[ℂ] ℂ := innerSL ℂ (evalVec w hw)

theorem diskEvalCLM_apply (w : ℂ) (hw : ‖w‖ < 1) (a : DiskSeq) :
    diskEvalCLM w hw a = diskEval a w := by
  change inner ℂ (evalVec w hw) a = _
  apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
  have he (n : ℕ) : evalVec w hw n = conj (w^n) := rfl
  simpa only [RCLike.inner_apply, he, starRingEnd_self_apply] using diskEval_hasSum a hw

/-- Inner in the coefficient model, equivalently multiplication is isometric. -/
def DiskInner (e : DiskSeq) : Prop := Orthonormal ℂ (powersOfShift e)

namespace DiskInner

variable {e f : DiskSeq}

def mult (he : DiskInner e) : DiskSeq →ₗᵢ[ℂ] DiskSeq :=
  (show Orthonormal ℂ (powersOfShift e) from he).orthogonalFamily.linearIsometry

theorem hasSum (he : DiskInner e) (a : DiskSeq) :
    HasSum (fun n => a n • powersOfShift e n) (he.mult a) :=
  (show Orthonormal ℂ (powersOfShift e) from he).orthogonalFamily.hasSum_linearIsometry a

theorem range_mult (he : DiskInner e) :
    LinearMap.range he.mult.toLinearMap = shiftSpan e := by
  unfold mult shiftSpan
  rw [OrthogonalFamily.range_linearIsometry]
  simp [← LinearMap.span_singleton_eq_range, ← Submodule.span_iUnion]

theorem eval_mult (he : DiskInner e) (a : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (he.mult a) w = diskEval e w * diskEval a w := by
  have h := (diskEvalCLM w hw).hasSum (he.hasSum a)
  simp only [map_smul, smul_eq_mul] at h
  simp only [diskEvalCLM_apply, diskEval_powersOfShift _ _ hw] at h
  apply h.unique
  simpa only [mul_assoc, mul_left_comm, mul_comm] using (diskEval_hasSum a hw).mul_left (diskEval e w)

theorem comm (he : DiskInner e) (hf : DiskInner f) : he.mult f = hf.mult e := by
  apply diskEval_ext
  intro z hz
  rw [he.eval_mult _ (norm_stripB_lt_one z hz), hf.eval_mult _ (norm_stripB_lt_one z hz), mul_comm]

end DiskInner

private theorem unit_perp {M L : Submodule ℂ DiskSeq} (hl : L ≤ M)
    (hc : IsClosed (L : Set DiskSeq)) (h : ¬ M ≤ L) :
    ∃ e ∈ M, ‖e‖ = 1 ∧ e ∈ Lᗮ := by
  have : IsClosed (L : Set DiskSeq) := hc
  have : CompleteSpace L := IsClosed.completeSpace_coe
  obtain ⟨x,hx,hxl⟩ := Set.not_subset.mp (show ¬(M : Set DiskSeq) ⊆ L from h)
  let y := x - L.starProjection x
  have hy : y ∈ M := M.sub_mem hx (hl (L.starProjection_apply_mem x))
  have hn : y ≠ 0 := fun h0 => hxl ((sub_eq_zero.mp h0).symm ▸ L.starProjection_apply_mem x)
  refine ⟨‖y‖⁻¹ • y, M.smul_of_tower_mem _ hy, ?_,
    (Lᗮ).smul_of_tower_mem _ (Submodule.sub_starProjection_mem_orthogonal x)⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

private theorem pure_shift {M : Submodule ℂ DiskSeq} (hn : M ≠ ⊥) :
    ¬ M ≤ M.map diskShift.toLinearMap := by
  intro h
  have hz (n : ℕ) (a : DiskSeq) (ha : a ∈ M) : a n = 0 := by
    induction n generalizing a with
    | zero =>
      obtain ⟨b,_,rfl⟩ := h ha
      exact diskShift_zero b
    | succ n ih =>
      obtain ⟨b,hb,rfl⟩ := h ha
      exact (diskShift_succ b n).trans (ih b hb)
  exact hn (M.eq_bot_iff.mpr fun a ha => lp.ext (funext fun n => hz n a ha))

private theorem wandering {M : Submodule ℂ DiskSeq} (hc : IsClosed (M : Set DiskSeq))
    (hs : ∀ a ∈ M, diskShift a ∈ M) (hn : M ≠ ⊥) :
    ∃ e ∈ M, ‖e‖ = 1 ∧ ∀ x ∈ M, inner ℂ (diskShift x) e = 0 := by
  have hl : M.map diskShift.toLinearMap ≤ M := by
    rintro _ ⟨a,ha,rfl⟩
    exact hs a ha
  have hcl : IsClosed (M.map diskShift.toLinearMap : Set DiskSeq) :=
    diskShift.isometry.isClosedEmbedding.isClosedMap _ hc
  obtain ⟨e,he,hu,ho⟩ := unit_perp hl hcl (pure_shift hn)
  exact ⟨e,he,hu,fun x hx => ho _ ⟨x,hx,rfl⟩⟩

private theorem inner_of_wandering {M : Submodule ℂ DiskSeq} (hc : IsClosed (M : Set DiskSeq))
    (hs : ∀ a ∈ M, diskShift a ∈ M) {e : DiskSeq} (he : e ∈ M) (hu : ‖e‖ = 1)
    (ho : ∀ x ∈ M, inner ℂ (diskShift x) e = 0) : DiskInner e := by
  have hp (n : ℕ) : powersOfShift e n ∈ M := shiftSpan_le hc hs he (powersOfShift_mem e n)
  constructor
  · intro i
    induction i with
    | zero => exact hu
    | succ i ih => rw [powersOfShift_succ, diskShift.norm_map, ih]
  · intro i j hij
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact (hij rfl).elim
      | succ j =>
        rw [powersOfShift_succ]
        exact inner_eq_zero_symm.mpr (ho _ (hp j))
    | succ i ih =>
      cases j with
      | zero => rw [powersOfShift_succ]; exact ho _ (hp i)
      | succ j =>
        rw [powersOfShift_succ, powersOfShift_succ, diskShift.inner_map_map]
        exact ih (fun h => hij (congrArg Nat.succ h))


private theorem perp_span {x e : DiskSeq}
    (h : ∀ n, inner ℂ x (powersOfShift e n) = 0) : x ∈ (shiftSpan e)ᗮ := by
  have hl : shiftSpan e ≤ (innerSL ℂ x).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (innerSL ℂ x).isClosed_ker
    rintro _ ⟨n,rfl⟩
    exact h n
  exact ((shiftSpan e).mem_orthogonal' x).mpr fun _ hy => hl hy

/-- Beurling's theorem for the unilateral shift in the disk coefficient space. -/
theorem beurling (M : Submodule ℂ DiskSeq) (hc : IsClosed (M : Set DiskSeq))
    (hs : ∀ a ∈ M, diskShift a ∈ M) (hn : M ≠ ⊥) :
    ∃ e ∈ M, DiskInner e ∧ shiftSpan e = M := by
  obtain ⟨e,he,hu,ho⟩ := wandering hc hs hn
  have hi := inner_of_wandering hc hs he hu ho
  have hl := shiftSpan_le hc hs he
  refine ⟨e,he,hi,le_antisymm hl ?_⟩
  by_contra h
  let N := M ⊓ (shiftSpan e)ᗮ
  have nc : IsClosed (N : Set DiskSeq) := hc.inter (shiftSpan e).isClosed_orthogonal
  have ns : ∀ a ∈ N, diskShift a ∈ N := by
    intro a ha
    refine ⟨hs _ ha.1, perp_span ?_⟩
    intro n
    cases n with
    | zero => exact ho _ ha.1
    | succ n =>
      rw [powersOfShift_succ, diskShift.inner_map_map]
      exact inner_eq_zero_symm.mp (ha.2 _ (powersOfShift_mem e n))
  have nn : N ≠ ⊥ := by
    obtain ⟨x,hx,h1,hp⟩ := unit_perp hl (shiftSpan_closed e) h
    intro hb
    have hx' : x ∈ N := ⟨hx,hp⟩
    rw [hb, Submodule.mem_bot] at hx'
    simp [hx'] at h1
  obtain ⟨f,hf,fu,fo⟩ := wandering nc ns nn
  have fi := inner_of_wandering nc ns hf fu fo
  have hp : hi.mult f ∈ shiftSpan e := by
    rw [← hi.range_mult]
    exact ⟨f,rfl⟩
  have hq : hi.mult f ∈ N := by
    apply shiftSpan_le nc ns hf
    rw [hi.comm fi, ← fi.range_mult]
    exact ⟨e,rfl⟩
  have hz : hi.mult f = 0 := inner_self_eq_zero.mp (hq.2 _ hp)
  have hh := hi.mult.norm_map f
  rw [hz, norm_zero, fu] at hh
  exact zero_ne_one hh

def diskOrbit (K : X) : Submodule ℂ DiskSeq :=
  (I K).comap diskUnitary.symm.toLinearEquiv.toLinearMap

theorem diskOrbit_image (K : X) : (diskOrbit K : Set DiskSeq) =
    diskUnitary '' (I K : Set X) := by
  ext a
  change diskUnitary.symm a ∈ I K ↔ _
  constructor
  · exact fun h => ⟨diskUnitary.symm a,h,diskUnitary.apply_symm_apply a⟩
  · rintro ⟨g,hg,rfl⟩
    rwa [diskUnitary.symm_apply_apply]

theorem diskOrbit_closed (K : X) : IsClosed (diskOrbit K : Set DiskSeq) :=
  (closedI K).preimage diskUnitary.symm.continuous

theorem diskOrbit_self (K : X) : diskUnitary K ∈ diskOrbit K := by
  change diskUnitary.symm (diskUnitary K) ∈ I K
  rw [diskUnitary.symm_apply_apply]
  simpa only [translate_zero] using orbit_mem K 0

theorem diskOrbit_ne_bot {K : X} (hn : K ≠ 0) : diskOrbit K ≠ ⊥ := by
  intro h
  have he := diskOrbit_self K
  rw [h, Submodule.mem_bot] at he
  exact hn (diskUnitary.injective (he.trans (map_zero _).symm))

theorem beurling_K :
    ∃ e ∈ diskOrbit Theta.K, DiskInner e ∧ shiftSpan e = diskOrbit Theta.K :=
  beurling _ (diskOrbit_closed _) (fun _ h => diskShift_mem_orbit h)
    (diskOrbit_ne_bot Theta.K_ne_zero)


theorem shiftSpan_invariant {e a : DiskSeq} (ha : a ∈ shiftSpan e) :
    diskShift a ∈ shiftSpan e := by
  have h : shiftSpan e ≤ (shiftSpan e).comap diskShift.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((shiftSpan_closed e).preimage diskShift.continuous)
    rintro _ ⟨n,rfl⟩
    change diskShift (powersOfShift e n) ∈ shiftSpan e
    rw [← powersOfShift_succ]
    exact powersOfShift_mem e _
  exact h ha

theorem DiskInner.mult_shift {e : DiskSeq} (he : DiskInner e) (a : DiskSeq) :
    he.mult (diskShift a) = diskShift (he.mult a) := by
  apply diskEval_ext
  intro z hz
  have hw := norm_stripB_lt_one z hz
  rw [he.eval_mult _ hw, diskEval_shift _ hw, diskEval_shift _ hw, he.eval_mult _ hw]
  ring

/-- Every isometric inner multiplier range containing the generator contains
all its real translates and therefore their closed span. -/
theorem DiskInner.orbit_le {e : DiskSeq} (he : DiskInner e) {K : X}
    (h : diskUnitary K ∈ shiftSpan e) : diskOrbit K ≤ shiftSpan e := by
  rw [← he.range_mult] at h
  obtain ⟨a,ha⟩ := h
  change he.mult a = diskUnitary K at ha
  have hI : I K ≤ (shiftSpan e).comap diskUnitary.toLinearEquiv.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((shiftSpan_closed e).preimage diskUnitary.continuous)
    rintro _ ⟨u,rfl⟩
    change diskUnitary (τ u K) ∈ shiftSpan e
    rw [← he.range_mult]
    refine ⟨diskUnitary (τ u (diskUnitary.symm a)), ?_⟩
    apply diskEval_ext
    intro z hz
    change diskEval (he.mult _) _ = _
    rw [he.eval_mult _ (norm_stripB_lt_one z hz), diskUnitary_translate _ _ _ hz,
      diskUnitary_translate _ _ _ hz, diskUnitary.apply_symm_apply, ← ha,
      he.eval_mult _ (norm_stripB_lt_one z hz)]
    ring
  intro b hb
  have ht : diskUnitary (diskUnitary.symm b) ∈ shiftSpan e := hI hb
  rwa [diskUnitary.apply_symm_apply] at ht

theorem diskOrbit_eq_shiftSpan {K : X} (hn : K ≠ 0) :
    diskOrbit K = shiftSpan (diskUnitary K) := by
  have hn' : shiftSpan (diskUnitary K) ≠ ⊥ := by
    intro h
    have hk : diskUnitary K ∈ shiftSpan (diskUnitary K) := powersOfShift_mem _ 0
    rw [h, Submodule.mem_bot] at hk
    exact hn (diskUnitary.injective (hk.trans (map_zero _).symm))
  obtain ⟨e,_,he,hspan⟩ := beurling _ (shiftSpan_closed _) (fun _ h => shiftSpan_invariant h) hn'
  refine le_antisymm ?_ (shiftSpan_le (diskOrbit_closed _)
    (fun _ h => diskShift_mem_orbit h) (diskOrbit_self K))
  rw [← hspan]
  apply he.orbit_le
  rw [hspan]
  exact powersOfShift_mem _ 0

/-- The residual factor is outer in the cyclic-vector sense. -/
theorem DiskInner.cyclic_factor {e : DiskSeq} (he : DiskInner e) {a : DiskSeq}
    (h : shiftSpan (he.mult a) = shiftSpan e) : shiftSpan a = ⊤ := by
  let L := (shiftSpan a).map he.mult.toLinearMap
  have hc : IsClosed (L : Set DiskSeq) :=
    he.mult.isometry.isClosedEmbedding.isClosedMap _ (shiftSpan_closed a)
  have hs : ∀ b ∈ L, diskShift b ∈ L := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨diskShift x, shiftSpan_invariant hx, he.mult_shift x⟩
  have hl : shiftSpan (he.mult a) ≤ L :=
    shiftSpan_le hc hs ⟨a,powersOfShift_mem _ 0,rfl⟩
  rw [h, ← he.range_mult] at hl
  apply top_unique
  intro x _
  obtain ⟨y,hy,hxy⟩ := hl (LinearMap.mem_range_self he.mult.toLinearMap x)
  exact he.mult.injective hxy ▸ hy

theorem inner_outer_K :
    ∃ (e : DiskSeq) (he : DiskInner e) (a : DiskSeq),
      he.mult a = diskUnitary Theta.K ∧ shiftSpan a = ⊤ ∧
      LinearMap.range he.mult.toLinearMap = diskOrbit Theta.K ∧
      ∀ z : ℂ, |z.im| < 1 → diskEval e (stripB z) * diskEval a (stripB z) =
        Arithmetic.Xi z / stripP z := by
  obtain ⟨e,_,he,hspan⟩ := beurling_K
  have hr := he.range_mult.trans hspan
  obtain ⟨a,ha⟩ := (show diskUnitary Theta.K ∈ LinearMap.range he.mult.toLinearMap by
    rw [hr]
    exact diskOrbit_self _)
  change he.mult a = diskUnitary Theta.K at ha
  refine ⟨e,he,a,ha,he.cyclic_factor ?_,hr,?_⟩
  · rw [ha, ← diskOrbit_eq_shiftSpan Theta.K_ne_zero, hspan]
  · intro z hz
    rw [← he.eval_mult _ (norm_stripB_lt_one z hz), ha, diskUnitary_K z hz]


theorem diskEvalCLM_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : diskEvalCLM w hw ≠ 0 := by
  intro h
  have hz : inner ℂ (evalVec w hw) (evalVec w hw) = 0 :=
    DFunLike.congr_fun h (evalVec w hw)
  have he := inner_self_eq_zero.mp hz
  have h0 : evalVec w hw 0 = 1 := by change conj (w^0) = 1; simp
  simp [he] at h0

theorem diskEval_ne_zero_of_cyclic {a : DiskSeq} (ha : shiftSpan a = ⊤)
    {w : ℂ} (hw : ‖w‖ < 1) : diskEval a w ≠ 0 := by
  intro hz
  have h : shiftSpan a ≤ (diskEvalCLM w hw).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (diskEvalCLM w hw).isClosed_ker
    rintro _ ⟨n,rfl⟩
    change diskEvalCLM w hw (powersOfShift a n) = 0
    rw [diskEvalCLM_apply, diskEval_powersOfShift a n hw, hz, mul_zero]
  rw [ha] at h
  exact diskEvalCLM_ne_zero hw (ContinuousLinearMap.ext fun x => h (Submodule.mem_top : x ∈ ⊤))

theorem DiskInner.norm_eval_le_one {e : DiskSeq} (he : DiskInner e)
    {w : ℂ} (hw : ‖w‖ < 1) : ‖diskEval e w‖ ≤ 1 := by
  have hp := norm_pos_iff.mpr (diskEvalCLM_ne_zero hw)
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul, ← norm_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
  have hb := (diskEvalCLM w hw).le_opNorm (he.mult a)
  rw [diskEvalCLM_apply, he.eval_mult _ hw, he.mult.norm_map] at hb
  change ‖diskEval e w * diskEvalCLM w hw a‖ ≤ _
  rwa [diskEvalCLM_apply]

#check powersOfShift
#print axioms powersOfShift
#check powersOfShift_succ
#print axioms powersOfShift_succ
#check shiftSpan
#print axioms shiftSpan
#check powersOfShift_mem
#print axioms powersOfShift_mem
#check shiftSpan_closed
#print axioms shiftSpan_closed
#check shiftSpan_le
#print axioms shiftSpan_le
#check diskEval_powersOfShift
#print axioms diskEval_powersOfShift
#check diskEvalCLM
#print axioms diskEvalCLM
#check diskEvalCLM_apply
#print axioms diskEvalCLM_apply
#check DiskInner
#print axioms DiskInner
#check DiskInner.mult
#print axioms DiskInner.mult
#check DiskInner.hasSum
#print axioms DiskInner.hasSum
#check DiskInner.range_mult
#print axioms DiskInner.range_mult
#check DiskInner.eval_mult
#print axioms DiskInner.eval_mult
#check DiskInner.comm
#print axioms DiskInner.comm
#check beurling
#print axioms beurling
#check diskOrbit
#print axioms diskOrbit
#check diskOrbit_image
#print axioms diskOrbit_image
#check diskOrbit_closed
#print axioms diskOrbit_closed
#check diskOrbit_self
#print axioms diskOrbit_self
#check diskOrbit_ne_bot
#print axioms diskOrbit_ne_bot
#check beurling_K
#print axioms beurling_K
#check shiftSpan_invariant
#print axioms shiftSpan_invariant
#check DiskInner.mult_shift
#print axioms DiskInner.mult_shift
#check DiskInner.orbit_le
#print axioms DiskInner.orbit_le
#check diskOrbit_eq_shiftSpan
#print axioms diskOrbit_eq_shiftSpan
#check DiskInner.cyclic_factor
#print axioms DiskInner.cyclic_factor
#check inner_outer_K
#print axioms inner_outer_K
#check diskEvalCLM_ne_zero
#print axioms diskEvalCLM_ne_zero
#check diskEval_ne_zero_of_cyclic
#print axioms diskEval_ne_zero_of_cyclic
#check DiskInner.norm_eval_le_one
#print axioms DiskInner.norm_eval_le_one

end HilbertPolya.Spectral.Translation
