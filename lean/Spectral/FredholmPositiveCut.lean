import Spectral.OperatorLimitFredholm
import Spectral.OperatorNuclear
import Spectral.OperatorMinMax
import Spectral.FredholmApproximation
import Spectral.FredholmCompression

/-!
F03.3. The positive compact injection is compressed on its actual modes,
with every eigenspace dimension retained. The proposed bound is the omitted
eigenvalue mass times the constant in the existing approximation-number
estimate. The finite determinant comparison uses the same carrier and cuts.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology InnerProductSpace Module
open scoped BigOperators Classical

namespace HilbertPolya.Spectral.Translation.FredholmPositiveCut

open OperatorLimitFredholm OperatorApproximation OperatorMinMax

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B : H →L[ℂ] H}

def term (hc : IsCompactOperator B) (i : Index B) : H →L[ℂ] H :=
  (i.1.val : ℂ) • rankOne ℂ (mode hc i) (mode hc i)

def cut (hc : IsCompactOperator B) (s : Finset (Index B)) : H →L[ℂ] H :=
  ∑ i ∈ s, term hc i

private theorem norm_term (hc : IsCompactOperator B) (hs : IsSelfAdjoint B) (i : Index B) :
    ‖term hc i‖ = ‖(i.1.val : ℂ)‖ := by
  simp [term, norm_smul, norm_rankOne, (mode_orthonormal hc hs).norm_eq_one i]

theorem hasSum_term (hc : IsCompactOperator B) (hp : OperatorEigenBasis.Positive B)
    (hi : Function.Injective B) (hu : Summable (fun i : Index B => ‖(i.1.val : ℂ)‖)) :
    HasSum (term hc) B := by
  have hterms : Summable (term hc) := .of_norm (hu.congr (fun i => (norm_term hc hp.1 i).symm))
  suffices he : (∑' i, term hc i) = B by
    exact (congrArg (HasSum (term hc)) he).mp hterms.hasSum
  apply ContinuousLinearMap.ext_on
  · intro x
    rw [← Submodule.topologicalClosure_coe, mode_total hc hp hi]
    trivial
  · rintro _ ⟨j, rfl⟩
    have ht := hterms.hasSum.mapL (ContinuousLinearMap.apply ℂ H (mode hc j))
    rw [mode_eigen]
    refine ht.tsum_eq.symm.trans ?_
    change (∑' i, term hc i (mode hc j)) = _
    rw [tsum_eq_single j]
    · simp [term, rankOne_apply, (mode_orthonormal hc hp.1).norm_eq_one j]
    · intro i hij
      simp [term, rankOne_apply, orthonormal_iff_ite.mp (mode_orthonormal hc hp.1) i j, hij]

omit [CompleteSpace H] in
private theorem trace_bound_of_series {I : Type*} (a : I → ℂ) (v : I → H)
    (hv : ∀ i, ‖v i‖ = 1) (ha : Summable (fun i => ‖a i‖))
    {T : H →L[ℂ] H} (ht : HasSum (fun i => a i • rankOne ℂ (v i) (v i)) T) :
    OrthonormalBound T (∑' i, ‖a i‖) := by
  intro m f g hf hg
  have hlim (j : Fin m) :=
    (ht.mapL (ContinuousLinearMap.apply ℂ H (f j))).mapL (innerSL ℂ (g j))
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ
    (fun j _ => (hlim j).norm)) ha.hasSum ?_
  filter_upwards with s
  refine (Finset.sum_le_sum fun j _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [ContinuousLinearMap.apply_apply, smul_apply, innerSL_apply_apply,
    inner_smul_right, norm_mul, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    simpa [hv i] using OperatorNuclear.one hf hg (v i) (v i))

/-- Trace-norm convergence on the directed set of all finite spectral cuts. -/
theorem trace_convergence (hc : IsCompactOperator B) (hp : OperatorEigenBasis.Positive B)
    (hi : Function.Injective B) (hu : Summable (fun i : Index B => ‖(i.1.val : ℂ)‖)) :
    (∀ s, Summable (singular (cut hc s - B))) ∧
      Tendsto (fun s => traceSum (cut hc s - B)) atTop (𝓝 0) := by
  let w (i : Index B) := ‖(i.1.val : ℂ)‖
  let b (s : Finset (Index B)) := ∑' i : {i // i ∉ s}, w i.val
  have hB := hasSum_term hc hp hi hu
  have hb (s : Finset (Index B)) : 0 ≤ b s := tsum_nonneg fun i => norm_nonneg _
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have he (s : Finset (Index B)) : b s = (∑' i, w i) - ∑ i ∈ s, w i := by
      exact eq_sub_of_add_eq' (hu.sum_add_tsum_subtype_compl s)
    have hw : Tendsto (fun s : Finset (Index B) => ∑ i ∈ s, w i) atTop (𝓝 (∑' i, w i)) :=
      hu.hasSum
    have ht := (tendsto_const_nhds (x := ∑' i, w i)).sub hw
    rw [sub_self] at ht
    exact ht.congr fun s => (he s).symm
  have hbd (s : Finset (Index B)) : OrthonormalBound (cut hc s - B) (b s) := by
    have htail : cut hc s + (∑' i : {i // i ∉ s}, term hc i.val) = B :=
      (hB.summable.sum_add_tsum_subtype_compl s).trans hB.tsum_eq
    have he : -(∑' i : {i // i ∉ s}, term hc i.val) = cut hc s - B := by
      calc
        _ = cut hc s - (cut hc s + ∑' i : {i // i ∉ s}, term hc i.val) := by abel
        _ = cut hc s - B := congrArg (fun T => cut hc s - T) htail
    have ht : HasSum (fun i : {i // i ∉ s} => -term hc i.val)
        (-(∑' i : {i // i ∉ s}, term hc i.val)) :=
      (hB.summable.subtype {i | i ∉ s}).hasSum.neg
    rw [he] at ht
    simpa only [b, norm_neg] using trace_bound_of_series (fun i : {i // i ∉ s} => -(i.val.1.val : ℂ))
      (fun i => mode hc i.val) (fun i => (mode_orthonormal hc hp.1).norm_eq_one i.val)
      ((hu.subtype {i | i ∉ s}).congr (fun i => (norm_neg (i.val.1.val : ℂ)).symm))
      (by simpa only [term, neg_smul] using ht)
  refine ⟨fun s => summable_singular _ (hb s) (hbd s), ?_⟩
  exact squeeze_zero (fun s => tsum_nonneg (singular_nonneg _))
    (fun s => traceSum_le _ (hb s) (hbd s)) (by simpa only [mul_zero] using hb0.const_mul 2)

/-- Enumerate the cuts by bounding the code of each index. The sequence
also works for finite and empty index types. -/
def exhaustion (I : Type*) [Countable I] (n : ℕ) : Finset I :=
  letI := Encodable.ofCountable I
  (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn

theorem exhaustion_monotone (I : Type*) [Countable I] : Monotone (exhaustion I) := by
  let := Encodable.ofCountable I
  intro n m h i hi
  simpa only [exhaustion, Finset.mem_preimage, Finset.mem_range] using
    (show Encodable.encode i < m from
      (show Encodable.encode i < n by simpa [exhaustion] using hi).trans_le h)

theorem exhaustion_tendsto (I : Type*) [Countable I] :
    Tendsto (exhaustion I) atTop atTop := by
  let := Encodable.ofCountable I
  apply (exhaustion_monotone I).tendsto_atTop_atTop
  intro s
  refine ⟨s.sup Encodable.encode + 1, fun i hi => ?_⟩
  simpa only [exhaustion, Finset.mem_preimage, Finset.mem_range] using
    Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode) hi)

theorem trace_exhaustion (hc : IsCompactOperator B) (hp : OperatorEigenBasis.Positive B)
    (hi : Function.Injective B) (hu : Summable (fun i : Index B => ‖(i.1.val : ℂ)‖))
    [Countable (Index B)] :
    (∀ n, Summable (singular (cut hc (exhaustion (Index B) n) - B))) ∧
      Tendsto (fun n => traceSum (cut hc (exhaustion (Index B) n) - B)) atTop (𝓝 0) := by
  obtain ⟨h, ht⟩ := trace_convergence hc hp hi hu
  exact ⟨fun n => h _, ht.comp (exhaustion_tendsto _)⟩

abbrev carrier (hc : IsCompactOperator B) (s : Finset (Index B)) : Submodule ℂ H :=
  Submodule.span ℂ (s.image (mode hc) : Set H)

instance (hc : IsCompactOperator B) (s : Finset (Index B)) :
    FiniteDimensional ℂ (carrier hc s) :=
  FiniteDimensional.span_of_finite ℂ (Finset.finite_toSet _)

theorem range_cut_le (hc : IsCompactOperator B) (s : Finset (Index B)) :
    (cut hc s).toLinearMap.range ≤ carrier hc s := by
  rintro _ ⟨x, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, cut, sum_apply, term, smul_apply, rankOne_apply]
  exact (carrier hc s).sum_mem fun i hi => (carrier hc s).smul_mem _ <|
    (carrier hc s).smul_mem _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))

instance (hc : IsCompactOperator B) (s : Finset (Index B)) :
    FiniteDimensional ℂ (cut hc s).toLinearMap.range :=
  Submodule.finiteDimensional_of_le (range_cut_le hc s)

theorem cut_eq_compression (hc : IsCompactOperator B) (hs : IsSelfAdjoint B)
    (s : Finset (Index B)) :
    cut hc s = (carrier hc s).starProjection ∘L B ∘L (carrier hc s).starProjection := by
  let e : OrthonormalBasis s ℂ (carrier hc s) := OrthonormalBasis.span (mode_orthonormal hc hs) s
  have he : (carrier hc s).starProjection = ∑ i : s, rankOne ℂ (mode hc i.val) (mode hc i.val) := by
    simpa only [e, OrthonormalBasis.span_apply] using e.starProjection_eq_sum_rankOne
  have hcomp : cut hc s = B ∘L (carrier hc s).starProjection := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, he, sum_apply, rankOne_apply,
      map_sum, map_smul, mode_eigen, cut, term, smul_apply]
    rw [Finset.sum_coe_sort (s := s) (f := fun i : Index B =>
      ⟪mode hc i, x⟫_ℂ • (i.1.val : ℂ) • mode hc i)]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  ext x
  rw [ContinuousLinearMap.comp_apply, ← hcomp]
  exact (Submodule.starProjection_eq_self_iff.mpr
    (range_cut_le hc s (LinearMap.mem_range_self (cut hc s).toLinearMap x))).symm

theorem detAt_cut (hc : IsCompactOperator B) (hs : IsSelfAdjoint B)
    (s : Finset (Index B)) (z : ℂ) :
    FredholmTransfer.detAt (cut hc s) z = compressionDet hc s z := by
  have hinv : ∀ x ∈ carrier hc s, B x ∈ carrier hc s := by
    have he : carrier hc s ≤ (carrier hc s).comap B.toLinearMap := by
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      change B (mode hc i) ∈ carrier hc s
      rw [mode_eigen]
      exact (carrier hc s).smul_mem _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))
    exact fun x hx => he hx
  rw [cut_eq_compression hc hs, ← FredholmCompression.compress,
    FredholmCompression.detAt_eq_restrict _ _ hinv]
  let e : OrthonormalBasis s ℂ (carrier hc s) := OrthonormalBasis.span (mode_orthonormal hc hs) s
  rw [← LinearMap.det_toMatrix e.toBasis]
  unfold compressionDet
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply]
  change ⟪(e i : H), (e j : H) - z ^ 2 • B (e j : H)⟫_ℂ = compression hc s z i j
  simp only [e, OrthonormalBasis.span_apply, compression]

theorem fredholmDet (hc : IsCompactOperator B) (hp : OperatorEigenBasis.Positive B)
    (hi : Function.Injective B) (hu : Summable (fun i : Index B => ‖(i.1.val : ℂ)‖)) :
    FredholmApproximation.FredholmDet B
      (fun z => ∏' i : Index B, (1 - z ^ 2 * (i.1.val : ℂ))) := by
  have hsup : Function.support (fun i : Index B => ‖(i.1.val : ℂ)‖) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    exact norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr i.1.property.1.ne')
  have : Countable (Index B) := Set.countable_univ_iff.mp (hsup ▸ hu.countable_support)
  have htrace := summable_singular B (tsum_nonneg (fun i : Index B => norm_nonneg (i.1.val : ℂ)))
    (trace_bound_of_series (fun i : Index B => (i.1.val : ℂ)) (mode hc)
      (mode_orthonormal hc hp.1).norm_eq_one hu (hasSum_term hc hp hi hu))
  let S (n : ℕ) := cut hc (exhaustion (Index B) n)
  refine FredholmApproximation.of_reference htrace S (trace_exhaustion hc hp hi hu) ?_
  have hd : TendstoLocallyUniformly (fun n => compressionDet hc (exhaustion (Index B) n))
      (fun z => ∏' i : Index B, (1 - z ^ 2 * (i.1.val : ℂ))) atTop := by
    intro u hu' z
    obtain ⟨a, ha, ht⟩ := tendstoLocallyUniformly_of_summable hc hp.1 hu u hu' z
    exact ⟨a, ha, (exhaustion_tendsto (Index B)).eventually ht⟩
  exact hd.congr fun n z => (detAt_cut hc hp.1 (exhaustion (Index B) n) z).symm

#check fredholmDet
#print axioms hasSum_term
#print axioms trace_convergence
#print axioms trace_exhaustion
#print axioms cut_eq_compression
#print axioms detAt_cut
#print axioms fredholmDet

end HilbertPolya.Spectral.Translation.FredholmPositiveCut
