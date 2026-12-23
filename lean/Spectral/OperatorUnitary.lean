import Spectral.OperatorTotal

/-! The strip-to-disk unitary of paper/quotient.tex §2.3 in coefficient coordinates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology

namespace HilbertPolya.Spectral.Translation

private def paired (z : StripPoint) : X × DiskSeq := (stripVector z, diskVector z)

private def pairs := Submodule.span ℂ (range paired)

private theorem pairs_inner {x y : X × DiskSeq} (hx : x ∈ pairs) (hy : y ∈ pairs) :
    inner ℂ x.1 y.1 = inner ℂ x.2 y.2 := by
  unfold pairs at hx hy
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨z,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨u,rfl⟩ := h
      exact (diskVector_inner z u).symm
    | zero => simp
    | add y v _ _ a b => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, a, b]
    | smul r y _ a => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, a]
  | zero => simp
  | add x v _ _ a b => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, a, b]
  | smul r x _ a => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, a]

private abbrev graph := pairs.topologicalClosure

private theorem graph_norm (x : graph) : ‖x.val.1‖ = ‖x.val.2‖ := by
  have hc : IsClosed {a : X × DiskSeq | ‖a.1‖ = ‖a.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  refine closure_minimal (s := (pairs : Set (X × DiskSeq))) ?_ hc x.property
  intro y hy
  change ‖y.1‖ = ‖y.2‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) y.2, pairs_inner hy hy]

private def first : graph →ₗᵢ[ℂ] X where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x.val.1‖ = ‖x.val‖
    rw [Prod.norm_def, graph_norm x, max_self]

private def second : graph →ₗᵢ[ℂ] DiskSeq where
  toFun x := x.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x.val.2‖ = ‖x.val‖
    rw [Prod.norm_def, graph_norm x, max_self]

private def pairPt (z : StripPoint) : graph :=
  ⟨paired z, subset_closure (Submodule.subset_span (mem_range_self z) : paired z ∈ pairs)⟩

private theorem onto {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : graph →ₗᵢ[ℂ] E) (v : StripPoint → E)
    (ht : (Submodule.span ℂ (range v)).topologicalClosure = ⊤)
    (hv : ∀ z, P (pairPt z) = v z) : Function.Surjective P := by
  have : IsClosed (graph : Set (X × DiskSeq)) := pairs.isClosed_topologicalClosure
  have : CompleteSpace graph := IsClosed.completeSpace_coe
  refine (LinearMap.range_eq_top (f := P.toLinearMap)).mp ?_
  refine top_unique ?_
  rw [← ht]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    P.isometry.isClosedEmbedding.isClosed_range
  rintro _ ⟨z,rfl⟩
  exact ⟨pairPt z, hv z⟩

private def leftEquiv : graph ≃ₗᵢ[ℂ] X :=
  LinearIsometryEquiv.ofSurjective first (onto first stripVector strip_total fun _ => rfl)

private def rightEquiv : graph ≃ₗᵢ[ℂ] DiskSeq :=
  LinearIsometryEquiv.ofSurjective second (onto second diskVector disk_total fun _ => rfl)

/-- The disk coordinates of a vector of the weighted space X. -/
def diskUnitary : X ≃ₗᵢ[ℂ] DiskSeq := leftEquiv.symm.trans rightEquiv

theorem diskUnitary_stripVector (z : StripPoint) : diskUnitary (stripVector z) = diskVector z := by
  change rightEquiv (leftEquiv.symm (leftEquiv (pairPt z))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Hardy space in its normalized monomial basis, with the first index zero. -/
def diskEval (a : DiskSeq) (w : ℂ) : ℂ := ∑' n : ℕ, a n * w ^ n

theorem diskEval_hasSum (a : DiskSeq) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => a n * w ^ n) (diskEval a w) := by
  refine (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left ‖a‖) ?_).hasSum
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) a n) (by positivity)

theorem diskEval_series (a : DiskSeq) :
    HasFPowerSeriesOnBall (diskEval a) (FormalMultilinearSeries.ofScalars ℂ (fun n => a n))
      0 1 := by
  refine ⟨?_, zero_lt_one, ?_⟩
  · let P := FormalMultilinearSeries.ofScalars ℂ (fun n => a n)
    have he := P.le_radius_of_bound (r := 1) ‖a‖ (by
      intro n
      simpa [P, FormalMultilinearSeries.ofScalars_norm] using
        lp.norm_apply_le_norm (by norm_num) a n)
    simpa using he
  · intro w hw
    have h : ‖w‖ < 1 := by
      simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] using hw
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
      diskEval_hasSum a h

theorem analyticOnNhd_diskEval (a : DiskSeq) :
    AnalyticOnNhd ℂ (diskEval a) {w | ‖w‖ < 1} := by
  intro w hw
  apply (diskEval_series a).analyticOnNhd
  simpa only [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one] using
    (show ‖w‖ < 1 from hw)

theorem diskVector_eval (z : StripPoint) (a : DiskSeq) :
    inner ℂ (diskVector z) a = stripP z * diskEval a (stripB z) := by
  refine (diskVector_hasSum z a).unique ?_
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    (diskEval_hasSum a (norm_stripB_lt_one z z.property)).mul_left (stripP z)

theorem fourier_diskUnitary (g : X) (z : ℂ) (hz : |z.im| < 1) :
    fourier g z = stripP z * diskEval (diskUnitary g) (stripB z) := by
  let s : StripPoint := ⟨z,hz⟩
  have he := diskVector_eval s (diskUnitary g)
  rw [← diskUnitary_stripVector, LinearIsometryEquiv.inner_map_map] at he
  have he' : jet 0 z hz g = stripP z * diskEval (diskUnitary g) (stripB z) := he
  simpa [jet_apply, fourier] using he'


theorem diskUnitary_norm_sq (g : X) :
    HasSum (fun n : ℕ => ‖diskUnitary g n‖ ^ 2) (‖g‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num) (diskUnitary g)

theorem fourier_diskUnitary_symm (a : DiskSeq) (z : ℂ) (hz : |z.im| < 1) :
    fourier (diskUnitary.symm a) z = stripP z * diskEval a (stripB z) := by
  rw [fourier_diskUnitary _ z hz, LinearIsometryEquiv.apply_symm_apply]

theorem diskEval_ext {a b : DiskSeq}
    (h : ∀ z : ℂ, |z.im| < 1 → diskEval a (stripB z) = diskEval b (stripB z)) : a = b := by
  apply diskUnitary.symm.injective
  apply fourier_real_injective
  funext t
  have ht : |(t : ℂ).im| < 1 := by simp
  exact (fourier_diskUnitary_symm a t ht).trans
    ((congrArg (stripP t * ·) (h t ht)).trans (fourier_diskUnitary_symm b t ht).symm)

theorem diskUnitary_K (z : ℂ) (hz : |z.im| < 1) :
    diskEval (diskUnitary Theta.K) (stripB z) = Arithmetic.Xi z / stripP z := by
  apply (eq_div_iff (stripP_ne_zero z hz)).mpr
  rw [mul_comm, ← fourier_diskUnitary _ z hz, fourier_K]

theorem fourier_translate (u : ℝ) (g : X) (z : ℂ) :
    fourier (τ u g) z = Complex.exp (Complex.I*u*z) * fourier g z := by
  rw [fourier, integral_translate_test g (fun x => Complex.exp (Complex.I*z*x)) u,
    fourier, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, show Complex.I*z*u = Complex.I*u*z by ring]
  ring_nf

theorem diskUnitary_translate (u : ℝ) (g : X) (z : ℂ) (hz : |z.im| < 1) :
    diskEval (diskUnitary (τ u g)) (stripB z) =
      Complex.exp (Complex.I*u*z) * diskEval (diskUnitary g) (stripB z) := by
  apply mul_left_cancel₀ (stripP_ne_zero z hz)
  rw [← fourier_diskUnitary _ z hz, fourier_translate, fourier_diskUnitary g z hz]
  ring

#check diskUnitary
#print axioms diskUnitary
#check diskUnitary_stripVector
#print axioms diskUnitary_stripVector
#check diskEval
#print axioms diskEval
#check diskEval_hasSum
#print axioms diskEval_hasSum
#check diskEval_series
#print axioms diskEval_series
#check analyticOnNhd_diskEval
#print axioms analyticOnNhd_diskEval
#check diskVector_eval
#print axioms diskVector_eval
#check fourier_diskUnitary
#print axioms fourier_diskUnitary
#check diskUnitary_norm_sq
#print axioms diskUnitary_norm_sq
#check fourier_diskUnitary_symm
#print axioms fourier_diskUnitary_symm
#check diskEval_ext
#print axioms diskEval_ext
#check diskUnitary_K
#print axioms diskUnitary_K
#check fourier_translate
#print axioms fourier_translate
#check diskUnitary_translate
#print axioms diskUnitary_translate

end HilbertPolya.Spectral.Translation
