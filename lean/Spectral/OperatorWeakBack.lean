import Spectral.OperatorWeak
import Spectral.OperatorBlock
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The converse ambient domain implication in paper/quotient.tex §2.2.
The increment is a signed interval integral in the weighted L² space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ContDiff ComplexConjugate
namespace HilbertPolya.Spectral.Translation

variable {g d : X}

private theorem inner_eq_weakTest (g : X) {f : Lp ℂ 2 (volume : Measure ℝ)}
    {φ : ℝ → ℂ} (hφ : f =ᵐ[volume] φ) (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    inner ℂ f ((memLp_volume g).toLp g) =
      weakTest (Complex.conjCLE.continuous.comp hc.continuous)
        (hs.comp_left (g := Complex.conjCLE) (map_zero _)) g := by
  rw [L2.inner_def, weakTest_apply]
  apply integral_congr_ae
  filter_upwards [hφ, (memLp_volume g).coeFn_toLp] with x hx hg
  rw [RCLike.inner_apply, hx, hg, Function.comp_apply, Complex.conjCLE_apply]

/-- Smooth compact tests for dx separate vectors in the weighted space X. -/
theorem weakTest_ext {a b : X}
    (h : ∀ (φ : ℝ → ℂ) (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ),
      weakTest hc.continuous hs a = weakTest hc.continuous hs b) : a = b := by
  have he : (memLp_volume a).toLp a = (memLp_volume b).toLp b := by
    refine ext_inner_left ℂ fun f => ?_
    have hd := Lp.dense_hasCompactSupport_contDiff (μ := (volume : Measure ℝ))
      (F := ℂ) (p := 2) (by norm_num)
    have hc : IsClosed {v : Lp ℂ 2 (volume : Measure ℝ) |
        inner ℂ v ((memLp_volume a).toLp a) = inner ℂ v ((memLp_volume b).toLp b)} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    refine closure_minimal ?_ hc (hd f)
    rintro v ⟨φ, hφ, hs, hφc⟩
    exact (inner_eq_weakTest a hφ hφc hs).trans
      ((h _ (Complex.conjCLE.contDiff.comp hφc) _).trans (inner_eq_weakTest b hφ hφc hs).symm)
  apply Lp.ext
  apply (withDensity_absolutelyContinuous volume weight).ae_le
  have ha := (memLp_volume a).coeFn_toLp
  rw [he] at ha
  exact ha.symm.trans (memLp_volume b).coeFn_toLp

theorem HasWeakDeriv.translate (h : HasWeakDeriv g d) (t : ℝ) :
    HasWeakDeriv (τ t g) (τ t d) := by
  intro φ hc hs
  rw [integral_translate_test, integral_translate_test]
  simpa only [deriv_comp_add_const] using h (fun x => φ (x+t))
    (hc.comp (contDiff_id.add contDiff_const)) (hs.comp_homeomorph (Homeomorph.addRight t))

/-- Differentiate each scalar test at every time, before assuming any strong derivative. -/
theorem HasWeakDeriv.test_deriv (h : HasWeakDeriv g d) (t : ℝ) {φ : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    HasDerivAt (fun u : ℝ => weakTest hc.continuous hs (τ u g))
      (weakTest hc.continuous hs (τ t (-d))) t := by
  have hd := hasDerivAt_translate_test (τ t g) hc hs
  rw [← sub_self t] at hd
  simp only [map_neg, weakTest_apply, h.translate t φ hc hs, neg_neg]
  simpa only [translate_add, sub_add_cancel] using hd.comp_sub_const t t

/-- The strong Bochner integral is oriented from zero to t, including negative t. -/
theorem HasWeakDeriv.increment (h : HasWeakDeriv g d) (t : ℝ) :
    τ t g - g = ∫ u in (0 : ℝ)..t, τ u (-d) := by
  apply weakTest_ext
  intro φ hc hs
  let L := weakTest hc.continuous hs
  have hi := continuous_translate (-d)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => h.test_deriv x hc hs)
    ((L.continuous.comp hi).intervalIntegrable _ _)
  rw [translate_zero] at he
  rw [map_sub, ← L.intervalIntegral_comp_comm (hi.intervalIntegrable 0 t)]
  exact he.symm

theorem HasWeakDeriv.increment_neg_integral (h : HasWeakDeriv g d) (t : ℝ) :
    τ t g - g = -(∫ u in (0 : ℝ)..t, τ u d) := by
  simp only [h.increment, map_neg, intervalIntegral.integral_neg]

theorem HasWeakDeriv.orbit (h : HasWeakDeriv g d) (t : ℝ) :
    HasDerivAt (fun u : ℝ => τ u g) (τ t (-d)) t := by
  have hi := continuous_translate (-d)
  have he : (fun u : ℝ => τ u g) = fun u => (∫ s in (0 : ℝ)..u, τ s (-d)) + g :=
    funext fun u => eq_add_of_sub_eq (h.increment u)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 t)
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).add_const g

theorem HasWeakDeriv.hasDerivAt (h : HasWeakDeriv g d) :
    HasDerivAt (fun u : ℝ => τ u g) (-d) 0 := by
  simpa only [translate_zero] using h.orbit 0

theorem hasWeakDeriv_iff : HasWeakDeriv g d ↔ HasDerivAt (fun u : ℝ => τ u g) (-d) 0 :=
  ⟨HasWeakDeriv.hasDerivAt, fun h => by simpa only [neg_neg] using hasWeakDeriv_of_hasDerivAt h⟩

theorem HasWeakDeriv.unique {e : X} (hd : HasWeakDeriv g d) (he : HasWeakDeriv g e) : d = e :=
  neg_injective (hd.hasDerivAt.unique he.hasDerivAt)

#check weakTest_ext
#print axioms weakTest_ext
#check HasWeakDeriv.translate
#print axioms HasWeakDeriv.translate
#check HasWeakDeriv.test_deriv
#print axioms HasWeakDeriv.test_deriv
#check HasWeakDeriv.increment
#print axioms HasWeakDeriv.increment
#check HasWeakDeriv.increment_neg_integral
#print axioms HasWeakDeriv.increment_neg_integral
#check HasWeakDeriv.orbit
#print axioms HasWeakDeriv.orbit
#check HasWeakDeriv.hasDerivAt
#print axioms HasWeakDeriv.hasDerivAt
#check hasWeakDeriv_iff
#print axioms hasWeakDeriv_iff
#check HasWeakDeriv.unique
#print axioms HasWeakDeriv.unique

end HilbertPolya.Spectral.Translation
