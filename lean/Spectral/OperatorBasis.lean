import Spectral.OperatorCompress

/-! Single and iterated disk factors in coefficient space, paper/quotient.tex §2.4. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ComplexConjugate InnerProductSpace Topology ENat

namespace HilbertPolya.Spectral.Translation.Blaschke

abbrev Node := {z : ℂ // ‖z‖ < 1}

def scale (a : Node) := Real.sqrt (1 - ‖a.val‖^2)

theorem scale_pos (a : Node) : 0 < scale a :=
  Real.sqrt_pos.mpr (by nlinarith [a.property, norm_nonneg a.val])

private theorem den_ne (a : Node) {w : ℂ} (hw : ‖w‖ < 1) : 1 - conj a.val * w ≠ 0 := by
  apply sub_ne_zero.mpr
  apply ne_of_apply_ne norm
  rw [norm_one, norm_mul, Complex.norm_conj]
  exact ((mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt a.property).ne'

private def raw (a : Node) : DiskSeq := by
  refine ⟨fun n => conj (a.val^n), memℓp_gen ?_⟩
  have hs := summable_geometric_of_lt_one (sq_nonneg ‖a.val‖)
    (show ‖a.val‖^2 < 1 by nlinarith [a.property, norm_nonneg a.val])
  simpa [norm_pow, ← pow_mul, Nat.mul_comm] using hs

private theorem raw_inner (a : Node) (f : DiskSeq) : inner ℂ (raw a) f = diskEval f a := by
  apply (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
  have h (n : ℕ) : raw a n = conj (a.val^n) := rfl
  simpa only [RCLike.inner_apply, h, starRingEnd_self_apply] using diskEval_hasSum f a.property

def kernel (a : Node) := (scale a : ℂ) • raw a

theorem kernel_inner (a : Node) (f : DiskSeq) :
    inner ℂ (kernel a) f = (scale a : ℂ) * diskEval f a := by
  rw [kernel, inner_smul_left, Complex.conj_ofReal, raw_inner]

theorem eval_kernel (a : Node) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (kernel a) w = (scale a : ℂ) / (1 - conj a.val * w) := by
  have h : ‖conj a.val * w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt a.property
  apply (diskEval_hasSum _ hw).unique
  have he (n : ℕ) : kernel a n = (scale a : ℂ) * conj (a.val^n) := rfl
  simpa only [he, map_pow, mul_pow, mul_assoc, div_eq_mul_inv] using
    (hasSum_geometric_of_norm_lt_one h).mul_left (scale a : ℂ)

theorem kernel_norm (a : Node) : ‖kernel a‖ = 1 := by
  have hp := scale_pos a
  have hs : scale a ^ 2 = 1 - ‖a.val‖^2 := Real.sq_sqrt (by
    nlinarith [a.property, norm_nonneg a.val])
  have ht : inner ℂ (kernel a) (kernel a) = 1 := by
    rw [kernel_inner, eval_kernel a a.property, ← mul_div_assoc,
      mul_comm (conj a.val), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      div_eq_iff (by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← hs]
                     exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hp.ne'))]
    rw [← Complex.ofReal_mul, ← sq, hs]
    push_cast
    ring
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (kernel a), ht]
  simp

private def den (a : Node) : (DiskSeq →L[ℂ] DiskSeq)ˣ :=
  Units.oneSub (conj a.val • diskShift.toContinuousLinearMap) (by
    rw [norm_smul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      diskShift.norm_toContinuousLinearMap_le).trans_lt a.property)

private theorem den_norm (a : Node) (x : DiskSeq) :
    ‖diskShift x - a.val • x‖ = ‖x - conj a.val • diskShift x‖ := by
  have he : ‖diskShift x - a.val • x‖^2 = ‖x - conj a.val • diskShift x‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul,
      Complex.norm_conj, diskShift.norm_map, inner_re_symm x, inner_smul_left,
      starRingEnd_self_apply, inner_smul_right]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

private def numerator (a : Node) : DiskSeq →L[ℂ] DiskSeq :=
  diskShift.toContinuousLinearMap - a.val • ContinuousLinearMap.id ℂ DiskSeq

/-- The factor (w−a)/(1−conj(a)w) as an isometry on the full space. -/
def factor (a : Node) : DiskSeq →ₗᵢ[ℂ] DiskSeq where
  toLinearMap := (numerator a ∘L ((den a)⁻¹).val).toLinearMap
  norm_map' x := by
    let y := ((den a)⁻¹).val x
    have he : (den a).val y = x := DFunLike.congr_fun (den a).val_inv x
    exact (den_norm a y).trans (congrArg norm he)

private theorem factor_den (a : Node) (x : DiskSeq) :
    factor a (x - conj a.val • diskShift x) = diskShift x - a.val • x := by
  have he : ((den a)⁻¹).val ((den a).val x) = x := DFunLike.congr_fun (den a).inv_val x
  exact congrArg (numerator a) he

def scalar (a : Node) (w : ℂ) := (w-a.val)/(1-conj a.val*w)

theorem eval_factor (a : Node) (f : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (factor a f) w = scalar a w * diskEval f w := by
  let x := ((den a)⁻¹).val f
  have he : f = x - conj a.val • diskShift x := (DFunLike.congr_fun (den a).val_inv f).symm
  rw [he, factor_den, ← diskEvalCLM_apply w hw, ← diskEvalCLM_apply w hw,
    map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    diskEvalCLM_apply, diskEvalCLM_apply, diskEval_shift _ hw, scalar]
  rw [div_mul_eq_mul_div, eq_div_iff (den_ne a hw)]
  ring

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

private theorem perp (a : Node) (f : DiskSeq)
    (hf : f ∈ (LinearMap.range (factor a).toLinearMap)ᗮ) :
    f = f 0 • raw a := by
  have step (n : ℕ) : f (n+1) = conj a.val * f n := by
    have h : inner ℂ (diskShift (delta n) - a.val • delta n) f = 0 :=
      hf _ ⟨_, factor_den a (delta n)⟩
    rwa [shift_delta, inner_sub_left, inner_smul_left, delta_inner, delta_inner, sub_eq_zero] at h
  apply lp.ext
  funext n
  change f n = f 0 * conj (a.val ^ n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step, ih, pow_succ, map_mul]
    ring

theorem mem_factor (a : Node) (f : DiskSeq) :
    f ∈ LinearMap.range (factor a).toLinearMap ↔ diskEval f a = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    change diskEval (factor a g) _ = _
    rw [eval_factor a g a.property, scalar, sub_self, zero_div, zero_mul]
  · intro hf
    let M := LinearMap.range (factor a).toLinearMap
    have hc : IsClosed (M : Set DiskSeq) := (factor a).isometry.isClosedEmbedding.isClosed_range
    have := hc.completeSpace_coe
    change f ∈ M
    rw [← M.orthogonal_orthogonal]
    intro g hg
    rw [perp a g hg, inner_smul_left, raw_inner, hf, mul_zero]

theorem factor_iff (a : Node) (f : DiskSeq) :
    f ∈ LinearMap.range (factor a).toLinearMap ↔ inner ℂ (kernel a) f = 0 := by
  rw [mem_factor, kernel_inner, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr
    (scale_pos a).ne')]

theorem split_factor (a : Node) (f : DiskSeq) :
    ∃ g : DiskSeq, f = inner ℂ (kernel a) f • kernel a + factor a g := by
  have h : f - inner ℂ (kernel a) f • kernel a ∈ LinearMap.range (factor a).toLinearMap := by
    rw [factor_iff, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      kernel_norm]
    simp
  obtain ⟨g,hg⟩ := h
  exact ⟨g, (sub_eq_iff_eq_add'.mp hg.symm)⟩

#check mem_factor
#print axioms mem_factor
#check factor_iff
#print axioms factor_iff
#check split_factor
#print axioms split_factor

/-- Increasing finite products, with the next factor on the right. -/
def productOp (p : ℕ → Node) : ℕ → DiskSeq →ₗᵢ[ℂ] DiskSeq
  | 0 => LinearIsometry.id
  | n+1 => (productOp p n).comp (factor (p n))

def tail (p : ℕ → Node) (n : ℕ) := LinearMap.range (productOp p n).toLinearMap

def vector (p : ℕ → Node) (n : ℕ) := productOp p n (kernel (p n))

variable (p : ℕ → Node)

theorem eval_product (n : ℕ) (f : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (productOp p n f) w =
      (∏ i ∈ Finset.range n, scalar (p i) w) * diskEval f w := by
  induction n generalizing f with
  | zero => simp [productOp]
  | succ n ih =>
    change diskEval (productOp p n (factor (p n) f)) w = _
    rw [ih, eval_factor _ _ hw, Finset.prod_range_succ, mul_assoc]

theorem eval_vector (n : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    diskEval (vector p n) w = (∏ i ∈ Finset.range n, scalar (p i) w) *
      (scale (p n) / (1 - conj (p n).val * w)) := by
  rw [vector, eval_product p n _ hw, eval_kernel _ hw]

theorem vector_norm (n : ℕ) : ‖vector p n‖ = 1 := by
  rw [vector, LinearIsometry.norm_map, kernel_norm]

theorem tail_succ (n : ℕ) (f : DiskSeq) :
    f ∈ tail p (n+1) ↔ f ∈ tail p n ∧ inner ℂ (vector p n) f = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨⟨factor (p n) g,rfl⟩, ?_⟩
    change inner ℂ (productOp p n (kernel (p n))) (productOp p n (factor (p n) g)) = 0
    rw [LinearIsometry.inner_map_map]
    exact (factor_iff _ _).mp ⟨g,rfl⟩
  · rintro ⟨⟨g,rfl⟩,hg⟩
    change inner ℂ (productOp p n (kernel (p n))) (productOp p n g) = 0 at hg
    rw [LinearIsometry.inner_map_map, ← factor_iff] at hg
    obtain ⟨b,hb⟩ := hg
    exact ⟨b,congrArg (productOp p n) hb⟩

theorem split_tail (n : ℕ) (f : DiskSeq) (hf : f ∈ tail p n) :
    ∃ g ∈ tail p (n+1), f = inner ℂ (vector p n) f • vector p n + g := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,hb⟩ := split_factor (p n) a
  refine ⟨productOp p (n+1) b,⟨b,rfl⟩,?_⟩
  change productOp p n a = inner ℂ (productOp p n (kernel (p n))) (productOp p n a) •
    productOp p n (kernel (p n)) + productOp p n (factor (p n) b)
  rw [LinearIsometry.inner_map_map, ← map_smul, ← map_add, ← hb]

theorem mem_tail (n : ℕ) (f : DiskSeq) :
    f ∈ tail p n ↔ ∀ i < n, inner ℂ (vector p i) f = 0 := by
  induction n with
  | zero => exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ => ⟨f,rfl⟩⟩
  | succ n ih =>
    rw [tail_succ, ih]
    exact ⟨fun h i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (h.1 i)
      (fun e => e.symm ▸ h.2), fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi),
        h n (Nat.lt_succ_self _)⟩⟩

theorem orthonormal : Orthonormal ℂ (vector p) := by
  have h (i j : ℕ) (hij : i < j) : inner ℂ (vector p i) (vector p j) = 0 :=
    (mem_tail p j _).mp ⟨kernel (p j),rfl⟩ i hij
  exact ⟨vector_norm p, fun i j hij => (lt_or_gt_of_ne hij).elim (h i j)
    (fun hj => inner_eq_zero_symm.mp (h j i hj))⟩

theorem intersection :
    (⨅ n, tail p n) = (Submodule.span ℂ (range (vector p)))ᗮ := by
  ext f
  rw [Submodule.mem_iInf, Submodule.mem_orthogonal']
  constructor
  · intro h
    have hl : Submodule.span ℂ (range (vector p)) ≤ (innerSL ℂ f).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact inner_eq_zero_symm.mp ((mem_tail p (i+1) f).mp (h _) i (Nat.lt_succ_self _))
    exact fun _ hx => hl hx
  · intro h n
    exact (mem_tail p n f).mpr fun i _ =>
      inner_eq_zero_symm.mp (h _ (Submodule.subset_span (mem_range_self i)))

#check productOp
#print axioms productOp
#check tail
#print axioms tail
#check vector
#print axioms vector
#check eval_product
#print axioms eval_product
#check eval_vector
#print axioms eval_vector
#check vector_norm
#print axioms vector_norm
#check tail_succ
#print axioms tail_succ
#check split_tail
#print axioms split_tail
#check mem_tail
#print axioms mem_tail
#check orthonormal
#print axioms orthonormal
#check intersection
#print axioms intersection

/-- Number of occurrences of w in the first n factors. -/
def count (n : ℕ) (w : ℂ) : ℕ :=
  ∑ i ∈ Finset.range n, if w = (p i).val then 1 else 0

theorem factor_order (a : Node) (f : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    analyticOrderAt (diskEval (factor a f)) w =
      (if w = a.val then 1 else 0 : ℕ∞) + analyticOrderAt (diskEval f) w := by
  let g := fun z : ℂ => (1 - conj a.val * z)⁻¹
  have hg : AnalyticAt ℂ g w :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (den_ne a hw)
  have hn : g w ≠ 0 := inv_ne_zero (den_ne a hw)
  have ha : AnalyticAt ℂ (fun z => z - a.val) w := analyticAt_id.sub analyticAt_const
  have he : diskEval (factor a f) =ᶠ[𝓝 w] ((fun z => z - a.val) * g) * diskEval f := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).eventually_mem hw] with z hz
    simp only [eval_factor _ _ hz, scalar, div_eq_mul_inv, Pi.mul_apply, g]
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (ha.mul hg) (analyticOnNhd_diskEval f w hw),
    analyticOrderAt_mul ha hg, hg.analyticOrderAt_eq_zero.mpr hn, add_zero]
  by_cases h : w = a.val
  · rw [ite_eq_left h, h, analyticOrderAt_id_sub_const_self]
  · rw [ite_eq_right h, analyticOrderAt_id_sub_const_of_ne h]

theorem product_order (n : ℕ) (f : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    analyticOrderAt (diskEval (productOp p n f)) w =
      count p n w + analyticOrderAt (diskEval f) w := by
  induction n generalizing f with
  | zero => simp [productOp, count]
  | succ n ih =>
    change analyticOrderAt (diskEval (productOp p n (factor (p n) f))) w = _
    rw [ih, factor_order _ _ hw, ← add_assoc]
    rw [count, count, Finset.sum_range_succ, Nat.cast_add]
    split <;> simp

theorem tail_order (n : ℕ) (f : DiskSeq) :
    f ∈ tail p n ↔ ∀ w : ℂ, ‖w‖ < 1 →
      (count p n w : ℕ∞) ≤ analyticOrderAt (diskEval f) w := by
  constructor
  · rintro ⟨g,rfl⟩ w hw
    change _ ≤ analyticOrderAt (diskEval (productOp p n g)) w
    rw [product_order p n g hw]
    exact le_self_add
  · induction n with
    | zero => exact fun _ => ⟨f,rfl⟩
    | succ n ih =>
      intro h
      have hle (w : ℂ) : count p n w ≤ count p (n+1) w := by
        rw [count, count, Finset.sum_range_succ]
        exact Nat.le_add_right _ _
      obtain ⟨g,hg⟩ := ih (fun w hw => (Nat.cast_le.mpr (hle w)).trans (h w hw))
      change productOp p n g = f at hg
      have ho := h (p n) (p n).property
      have hs : count p (n+1) (p n) = count p n (p n) + 1 := by
        rw [count, count, Finset.sum_range_succ]
        simp
      rw [← hg, product_order p n g (p n).property, hs, Nat.cast_add, Nat.cast_one,
        ENat.add_le_add_iff_left (ENat.natCast_ne_top _)] at ho
      have hz : diskEval g (p n) = 0 := by
        by_contra hn
        rw [(analyticOnNhd_diskEval g _ (p n).property).analyticOrderAt_eq_zero.mpr hn] at ho
        exact one_pos.not_ge ho
      obtain ⟨b,hb⟩ := (mem_factor (p n) g).mpr hz
      exact ⟨b,(congrArg (productOp p n) hb).trans hg⟩

/-- The enumeration condition specifies only multiplicities, with no order
restriction. Every prefix respects the order, and some prefix exhausts it. -/
def ListsZeros : Prop :=
  ∀ z : ℂ, |z.im| < 1 →
    (∀ n, count p n (stripB z) ≤ Arithmetic.XiOrder z) ∧
    ∃ n, count p n (stripB z) = Arithmetic.XiOrder z

theorem intersection_orbit (hp : ListsZeros p) : (⨅ n, tail p n) = diskOrbit Theta.K := by
  ext f
  rw [Submodule.mem_iInf, Compression.orbit_eq_jetSpace, jetSpace_iff_order]
  constructor
  · intro h z hz
    obtain ⟨n,hn⟩ := (hp z hz).2
    have ho := (tail_order p n f).mp (h n) _ (norm_stripB_lt_one z hz)
    rwa [hn, Arithmetic.XiOrder, Nat.cast_analyticOrderNatAt (Arithmetic.Xi_order_finite z)] at ho
  · intro h n
    apply (tail_order p n f).mpr
    intro w hw
    have hi := stripInv_mem hw
    have ht := h _ hi
    have hu : (count p n (stripB (stripInv w)) : ℕ∞) ≤ Arithmetic.XiOrder (stripInv w) :=
      Nat.cast_le.mpr ((hp _ hi).1 n)
    rw [Arithmetic.XiOrder, Nat.cast_analyticOrderNatAt (Arithmetic.Xi_order_finite _)] at hu
    simpa only [stripB_stripInv hw] using hu.trans ht

#check count
#print axioms count
#check factor_order
#print axioms factor_order
#check product_order
#print axioms product_order
#check tail_order
#print axioms tail_order
#check ListsZeros
#print axioms ListsZeros
#check intersection_orbit
#print axioms intersection_orbit

theorem vector_mem (hp : ListsZeros p) (n : ℕ) : vector p n ∈ Compression.model := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro f hf
  rw [← intersection_orbit p hp, Submodule.mem_iInf] at hf
  exact (mem_tail p (n+1) _).mp (hf _) _ (Nat.lt_succ_self _)

def modelVector (hp : ListsZeros p) (n : ℕ) : Compression.model :=
  ⟨vector p n, vector_mem p hp n⟩

private theorem model_orthonormal (hp : ListsZeros p) :
    Orthonormal ℂ (modelVector p hp) :=
  ⟨vector_norm p, fun _ _ h => (orthonormal p).2 h⟩

private theorem model_total (hp : ListsZeros p) :
    (Submodule.span ℂ (range (modelVector p hp)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hm : f.val ∈ diskOrbit Theta.K := by
    rw [← intersection_orbit p hp, Submodule.mem_iInf]
    intro n
    exact (mem_tail p n f.val).mpr fun i _ =>
      hf _ (Submodule.subset_span (mem_range_self i))
  exact Subtype.ext (inner_self_eq_zero.mp (f.property _ hm))

def basis (hp : ListsZeros p) : HilbertBasis ℕ ℂ Compression.model :=
  HilbertBasis.mkOfOrthogonalEqBot (model_orthonormal p hp) (model_total p hp)

theorem basis_val (hp : ListsZeros p) (n : ℕ) :
    (basis p hp n).val = vector p n := by
  rw [basis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

variable {h : ℂ → ℂ} {M : ℝ}

theorem commute (hh : Compression.Symbol h M) (n : ℕ) (f : DiskSeq) :
    hh.mult (productOp p n f) = productOp p n (hh.mult f) := by
  apply diskEval_ext
  intro z hz
  have hw := norm_stripB_lt_one z hz
  rw [hh.eval_mult _ hw, eval_product p n _ hw, eval_product p n _ hw, hh.eval_mult _ hw]
  ring

theorem diagonal (hh : Compression.Symbol h M) (n : ℕ) :
    inner ℂ (vector p n) (hh.mult (vector p n)) = h (stripInv (p n)) := by
  rw [vector, commute p hh, LinearIsometry.inner_map_map, kernel_inner,
    hh.eval_mult _ (p n).property, mul_left_comm, ← kernel_inner,
    inner_self_eq_norm_sq_to_K, kernel_norm]
  simp

theorem basis_diagonal (hp : ListsZeros p) (hh : Compression.Symbol h M) (n : ℕ) :
    inner ℂ (basis p hp n) (hh.L (basis p hp n)) = h (stripInv (p n)) := by
  rw [hh.L_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, basis_val]
  exact diagonal p hh n

theorem basis_diagonal_strip (hp : ListsZeros p) (hh : Compression.Symbol h M) (n : ℕ)
    {z : ℂ} (hz : |z.im| < 1) (he : (p n).val = stripB z) :
    inner ℂ (basis p hp n) (hh.L (basis p hp n)) = h z := by
  rw [hh.L_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, basis_val,
    vector, commute p hh, LinearIsometry.inner_map_map, kernel_inner, he,
    hh.eval_mult_strip _ hz, mul_left_comm, ← he, ← kernel_inner,
    inner_self_eq_norm_sq_to_K, kernel_norm]
  simp

#check vector_mem
#print axioms vector_mem
#check modelVector
#print axioms modelVector
#check basis
#print axioms basis
#check basis_val
#print axioms basis_val
#check commute
#print axioms commute
#check diagonal
#print axioms diagonal
#check basis_diagonal
#print axioms basis_diagonal
#check basis_diagonal_strip
#print axioms basis_diagonal_strip

#check Node
#print axioms Node
#check scale
#print axioms scale
#check scale_pos
#print axioms scale_pos
#check kernel
#print axioms kernel
#check kernel_inner
#print axioms kernel_inner
#check eval_kernel
#print axioms eval_kernel
#check kernel_norm
#print axioms kernel_norm
#check factor
#print axioms factor
#check scalar
#print axioms scalar
#check eval_factor
#print axioms eval_factor

end HilbertPolya.Spectral.Translation.Blaschke
