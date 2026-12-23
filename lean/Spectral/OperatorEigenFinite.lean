import Mathlib.Analysis.InnerProductSpace.Spectrum

set_option autoImplicit false

namespace HilbertPolya.Spectral.OperatorEigenFinite

open Set Module End

/-- A positively separated family in a totally bounded set has a finite index type. -/
theorem finite_of_totallyBounded_separated {I X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : TotallyBounded s) (f : I → X) (hf : ∀ i, f i ∈ s)
    {r : ℝ} (hr : 0 < r) (hsep : Pairwise fun i j => r ≤ dist (f i) (f j)) :
    Finite I := by
  classical
  obtain ⟨t, ht, hc⟩ := Metric.totallyBounded_iff.mp hs (r / 2) (by positivity)
  have hcenter (i : I) : ∃ y : t, dist (f i) y < r / 2 := by
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hc (hf i))
    obtain ⟨hyt, hb⟩ := mem_iUnion.mp hy
    exact ⟨⟨y, hyt⟩, hb⟩
  choose g hg using hcenter
  let := ht.fintype
  refine Finite.of_injective g (fun i j hij => ?_)
  by_contra hne
  have h := dist_triangle_right (f i) (f j) (g i : X)
  have hj := hg j
  rw [← hij] at hj
  linarith [hg i, hsep hne]

/-- A compact operator cannot send an infinite bounded family to a positively
separated family. -/
theorem finite_of_compactOperator_separated {I 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT : IsCompactOperator T) (x : I → E)
    {R r : ℝ} (hx : ∀ i, ‖x i‖ ≤ R) (hr : 0 < r)
    (hsep : Pairwise fun i j => r ≤ dist (T (x i)) (T (x j))) : Finite I := by
  obtain ⟨K, hK, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := T.toLinearMap) hT R
  exact finite_of_totallyBounded_separated hK.totallyBounded (fun i => T (x i))
    (fun i => hsub ⟨x i, by simpa using hx i, rfl⟩) hr hsep

/-- A compact operator on an inner product space has finitely many eigenvalues outside every
open ball of positive radius about zero. -/
theorem finite_hasEigenvalue_norm_ge {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) :
    Set.Finite {μ : 𝕜 | HasEigenvalue T.toLinearMap μ ∧ r ≤ ‖μ‖} := by
  classical
  let S := {μ : 𝕜 | HasEigenvalue T.toLinearMap μ ∧ r ≤ ‖μ‖}
  by_contra hinf
  let e : ℕ ↪ S := Set.Infinite.natEmbedding S hinf
  let μ (n : ℕ) : 𝕜 := (e n).val
  choose v hv using fun n : ℕ => (e n).property.1.exists_hasEigenvector
  have hTv (n : ℕ) : T (v n) = μ n • v n := (hv n).apply_eq_smul
  have hli : LinearIndependent 𝕜 v :=
    eigenvectors_linearIndependent' T.toLinearMap μ
      (fun _ _ h => e.injective (Subtype.ext h)) v hv
  let B (n : ℕ) : Submodule 𝕜 E := Submodule.span 𝕜 (v '' Iio n)
  have hB (n : ℕ) : FiniteDimensional 𝕜 (B n) :=
    FiniteDimensional.span_of_finite 𝕜 ((Set.finite_Iio n).image v)
  have hvB {m n : ℕ} (h : m < n) : v m ∈ B n :=
    Submodule.subset_span ⟨m, h, rfl⟩
  have hmono : Monotone B := fun _ _ h => Submodule.span_mono (image_mono (Iio_subset_Iio h))
  have hinv (n : ℕ) {y : E} (hy : y ∈ B n) : T y ∈ B n := by
    have hle : B n ≤ (B n).comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change T (v i) ∈ B n
      rw [hTv]
      exact (B n).smul_mem _ (hvB hi)
    exact hle hy
  let p (n : ℕ) : E := (B n).starProjection (v n)
  have hp (n : ℕ) : p n ∈ B n := (B n).starProjection_apply_mem _
  let w (n : ℕ) : E := v n - p n
  have hw (n : ℕ) : w n ∈ (B n)ᗮ := (B n).sub_starProjection_mem_orthogonal _
  have hwne (n : ℕ) : w n ≠ 0 := by
    intro hz
    have hz' : v n = p n := sub_eq_zero.mp hz
    exact hli.notMem_span_image (s := Iio n) (by simp) (hz' ▸ hp n)
  let a (n : ℕ) : 𝕜 := (↑(‖w n‖⁻¹) : 𝕜)
  let x (n : ℕ) : E := a n • w n
  have hnorm (n : ℕ) : ‖x n‖ = 1 := by
    rw [show x n = a n • w n from rfl, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hwne n))
  have hxB {m n : ℕ} (h : m < n) : x m ∈ B n :=
    (B n).smul_mem _ ((B n).sub_mem (hvB h) (hmono h.le (hp m)))
  have hsep {m n : ℕ} (h : m < n) : r ≤ dist (T (x n)) (T (x m)) := by
    let z := a n • (μ n • p n - T (p n)) - T (x m)
    have hz : z ∈ B n := (B n).sub_mem
      ((B n).smul_mem _ ((B n).sub_mem ((B n).smul_mem _ (hp n)) (hinv n (hp n))))
      (hinv n (hxB h))
    have hdecomp : T (x n) - T (x m) = z + μ n • x n := by
      dsimp [x, w, z]
      simp only [map_smul, map_sub, hTv, smul_sub]
      rw [smul_comm (μ n) (a n) (v n), smul_comm (μ n) (a n) (p n)]
      abel
    have ho : inner 𝕜 z (μ n • x n) = 0 :=
      ((B n).mem_orthogonal _).mp
        (((B n)ᗮ).smul_mem (μ n) (((B n)ᗮ).smul_mem (a n) (hw n))) z hz
    rw [dist_eq_norm, hdecomp]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    rw [norm_smul, hnorm, mul_one] at hsq
    have hrn : r ≤ ‖μ n‖ := (e n).property.2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hrn) (show 0 ≤ ‖μ n‖ + r by positivity)])
  have hfin := finite_of_compactOperator_separated T hT x
    (R := 1) (fun n => (hnorm n).le) hr (fun i j h => by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [dist_comm]
        exact hsep hlt
      · exact hsep hgt)
  exact _root_.not_finite ℕ

/-- Outside every open ball of positive radius about zero the spectrum of a
compact operator on a Hilbert space is finite. -/
theorem finite_spectrum_norm_ge {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E) (hT : IsCompactOperator T) {r : ℝ} (hr : 0 < r) :
    Set.Finite {μ : 𝕜 | μ ∈ spectrum 𝕜 T ∧ r ≤ ‖μ‖} := by
  apply (finite_hasEigenvalue_norm_ge T hT hr).subset
  intro μ hμ
  have hne : μ ≠ 0 := by
    intro he
    exact hr.not_ge (by simpa [he] using hμ.2)
  exact ⟨(hT.hasEigenvalue_iff_mem_spectrum hne).mpr hμ.1, hμ.2⟩

#check finite_hasEigenvalue_norm_ge
#check finite_spectrum_norm_ge
#print axioms finite_of_totallyBounded_separated
#print axioms finite_of_compactOperator_separated
#print axioms finite_hasEigenvalue_norm_ge
#print axioms finite_spectrum_norm_ge

end HilbertPolya.Spectral.OperatorEigenFinite
