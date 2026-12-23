import Spectral.OperatorBeta
import Spectral.OperatorWeakBack
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Total order-zero evaluation vectors in the strip and in disk coordinates. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped Convolution Real ComplexConjugate Topology

namespace HilbertPolya.Spectral.Translation

/-- Mathlib uses a negative sign and cycles per unit on the real line. -/
theorem fourier_real_rescale (a : X) (w : ℝ) :
    𝓕 (fun x : ℝ => a x) w = fourier a ↑(-2 * π * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, fourier]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [smul_eq_mul]
  push_cast
  ring_nf

private theorem convolution_zero {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (h : 𝓕 g = 0) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) = 0 := by
  funext w
  rw [Real.fourier_eq, Pi.zero_apply]
  simp_rw [convolution_def, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap]
  · apply integral_eq_zero_of_ae
    refine ae_of_all _ fun y => ?_
    have he := congrFun h w
    rw [Real.fourier_eq, Pi.zero_apply] at he
    dsimp only [Pi.zero_apply]
    rw [← mul_zero ((𝐞 (-inner ℝ y w) : ℂ) * f y), ← he, ← integral_const_mul]
    rw [← integral_sub_right_eq_self (fun x : ℝ =>
      ((𝐞 (-inner ℝ y w) : ℂ) * f y) * (𝐞 (-inner ℝ x w) • g x)) y]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [show -inner ℝ x w = -inner ℝ y w + -inner ℝ (x-y) w by
      rw [inner_sub_left]; ring, AddChar.map_add_eq_mul, Circle.coe_mul,
      Circle.smul_def, smul_eq_mul, ContinuousLinearMap.mul_apply']
    ring
  · have hi := hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg
    refine hi.mono ?_ ?_
    · have hc : Continuous fun p : ℝ × ℝ => (𝐞 (-inner ℝ p.1 w) : ℂ) :=
        (Real.continuous_fourierChar.comp (show Continuous (fun p : ℝ × ℝ =>
          -inner ℝ p.1 w) by fun_prop)).subtype_val
      exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards with p using by simp [Function.uncurry]

theorem eq_zero_of_fourier_real {a : X} (h : ∀ t : ℝ, fourier a t = 0) : a = 0 := by
  have ha : Integrable (fun x : ℝ => a x) := by
    simpa [jetSymbol] using integrable_jet 0 0 (by norm_num) a
  have hz : 𝓕 (fun x : ℝ => a x) = 0 :=
    funext fun w => (fourier_real_rescale a w).trans (h _)
  apply weakTest_ext
  intro φ hc hs
  let f := φ ∘ Homeomorph.neg ℝ
  have fc : Continuous f := hc.continuous.comp (Homeomorph.neg ℝ).continuous
  have fs : HasCompactSupport f := hs.comp_homeomorph _
  have fi := fc.integrable_of_hasCompactSupport fs (μ := volume)
  have H := convolution_zero fi ha hz
  have h' := (fs.continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ) fc
    ha.locallyIntegrable).fourierInv_fourier_eq (fi.integrable_convolution _ ha)
      (by rw [H]; exact integrable_zero _ _ _)
  rw [H] at h'
  have hh := congrFun h'.symm 0
  rw [← convolution_flip, convolution_def, Real.fourierInv_eq] at hh
  rw [map_zero, weakTest_apply]
  simpa [f, mul_comm] using hh

theorem fourier_real_injective :
    Function.Injective (fun a : X => fun t : ℝ => fourier a t) := by
  intro a b h
  apply sub_eq_zero.mp
  apply eq_zero_of_fourier_real
  intro t
  have ht : |(t : ℂ).im| < 1 := by simp
  have he (c : X) : jet 0 t ht c = fourier c t := by simp [jet_apply, fourier]
  rw [← he, map_sub, he, he]
  exact sub_eq_zero.mpr (congrFun h t)

theorem fourier_injective : Function.Injective fourier :=
  fun _ _ h => fourier_real_injective (funext fun t => congrFun h t)

abbrev StripPoint := {z : ℂ // |z.im| < 1}

def stripVector (z : StripPoint) : X := jetVector 0 z.1 z.2

theorem strip_total :
    (Submodule.span ℂ (range stripVector)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro a ha
  apply eq_zero_of_fourier_real
  intro t
  let z : StripPoint := ⟨t, by simp⟩
  have he : jet 0 z.val z.property a = 0 :=
    ha (stripVector z) (Submodule.subset_span (mem_range_self _))
  simpa [jet_apply, z, fourier] using he

/-- In particular the disk parameters of the strip contain a neighborhood of zero. -/
theorem stripB_map_nhds : Filter.map stripB (𝓝 0) = 𝓝 0 := by
  have hd := (hasStrictDerivAt_id (0 : ℂ)).const_mul (stripD : ℂ)
  have he := hd.cexp
  have hn := hd.neg.cexp
  have h : HasStrictDerivAt stripB (stripD : ℂ) 0 := by
    convert ((he.sub hn).div_const 2).div ((he.add hn).div_const 2) (by norm_num) using 1
    · rfl
    · norm_num
  have hp : 0 < stripD := by unfold stripD; positivity
  simpa [show stripB 0 = 0 by simp [stripB, Complex.tanh_eq_sinh_div_cosh]] using
    h.map_nhds_eq (Complex.ofReal_ne_zero.mpr hp.ne')

abbrev DiskSeq := lp (fun _ : ℕ => ℂ) 2

/-- The coefficients conjugate the weighted monomials in the first slot. -/
def diskVector (z : StripPoint) : DiskSeq := by
  refine ⟨fun n => conj (stripP z * stripB z ^ n), memℓp_gen ?_⟩
  have h := norm_stripB_lt_one z z.property
  have hr := summable_geometric_of_lt_one (sq_nonneg ‖stripB z‖)
    (show ‖stripB z‖ ^ 2 < 1 by nlinarith [norm_nonneg (stripB z)])
  simpa [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm] using
    hr.mul_left (‖stripP z‖ ^ 2)

theorem diskVector_apply (z : StripPoint) (n : ℕ) :
    diskVector z n = conj (stripP z * stripB z ^ n) := rfl

theorem diskVector_hasSum (z : StripPoint) (a : DiskSeq) :
    HasSum (fun n : ℕ => (stripP z * stripB z ^ n) * a n) (inner ℂ (diskVector z) a) := by
  simpa only [RCLike.inner_apply, diskVector_apply, starRingEnd_self_apply, mul_comm] using
    lp.hasSum_inner (𝕜 := ℂ) (diskVector z) a

theorem diskVector_inner (z u : StripPoint) :
    inner ℂ (diskVector z) (diskVector u) = inner ℂ (stripVector z) (stripVector u) :=
  (diskVector_hasSum z (diskVector u)).unique (jetVector_inner_hasSum z u z.property u.property)

theorem disk_total :
    (Submodule.span ℂ (range diskVector)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro a ha
  have hp : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => a n)) 0 := by
    rw [hasFPowerSeriesAt_iff, ← stripB_map_nhds, eventually_map]
    have hs : {w : ℂ | |w.im| < 1} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by simp)
    filter_upwards [hs] with w hw
    let z : StripPoint := ⟨w,hw⟩
    have he : inner ℂ (diskVector z) a = 0 :=
      ha (diskVector z) (Submodule.subset_span (mem_range_self _))
    have ht := (diskVector_hasSum z a).mul_left (stripP z)⁻¹
    rw [he, mul_zero] at ht
    simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (stripP_ne_zero z z.property), one_mul] using ht
  apply lp.ext
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp
    (hp.eq_zero_of_eventually (Eventually.of_forall fun _ => rfl))


#check fourier_real_rescale
#print axioms fourier_real_rescale
#check eq_zero_of_fourier_real
#print axioms eq_zero_of_fourier_real
#check fourier_real_injective
#print axioms fourier_real_injective
#check fourier_injective
#print axioms fourier_injective
#check StripPoint
#print axioms StripPoint
#check stripVector
#print axioms stripVector
#check strip_total
#print axioms strip_total
#check stripB_map_nhds
#print axioms stripB_map_nhds
#check DiskSeq
#print axioms DiskSeq
#check diskVector
#print axioms diskVector
#check diskVector_apply
#print axioms diskVector_apply
#check diskVector_hasSum
#print axioms diskVector_hasSum
#check diskVector_inner
#print axioms diskVector_inner
#check disk_total
#print axioms disk_total

end HilbertPolya.Spectral.Translation
