import Spectral.PhaseLength

/-! Transfer from the reflected positive-gain set to the exceptional
length. The approximation is in integral norm over the whole band. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral
open MeasureTheory Filter Set

theorem band_transfer {A : Set ℝ} {R C L η : ℝ} {f g : ℝ → ℝ}
    (hlen : C + 1 < volume.real A)
    (hsub : ∀ δ ∈ A, -δ ∈ Icc (-R) R)
    (gain : ∀ δ ∈ A, L + η < g (-δ))
    (hη : 0 < η)
    (hint : IntegrableOn (fun u => |f u - g u|) (Icc (-R) R))
    (hclose : (∫ u in Icc (-R) R, |f u - g u|) ≤ η) :
    C < volume.real {u ∈ Icc (-R) R | L ≤ f u} := by
  let D := Icc (-R) R
  let U := {u ∈ D | L ≤ f u}
  let B := {u | η ≤ |f u - g u|} ∩ D
  have hb : volume.real B ≤ 1 := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun u => abs_nonneg (f u - g u))) hint η
    rw [Measure.real,Measure.restrict_apply' measurableSet_Icc] at h
    apply le_of_mul_le_mul_left _ hη
    rw [mul_one]
    exact h.trans hclose
  have incl : Neg.neg ⁻¹' A ⊆ U ∪ B := by
    intro u hu
    have hd := hsub (-u) hu
    have hg := gain (-u) hu
    rw [neg_neg] at hd hg
    by_cases hf : L ≤ f u
    · exact Or.inl ⟨hd,hf⟩
    · exact Or.inr ⟨le_trans (by linarith only [hf,hg] : η ≤ -(f u - g u))
        (neg_le_abs _),hd⟩
  have small : U ∪ B ⊆ D := union_subset (fun _ h => h.1) (fun _ h => h.2)
  have h := measureReal_mono (μ := volume) incl
    (measure_ne_top_of_subset small measure_Icc_lt_top.ne)
  have hr : volume.real (Neg.neg ⁻¹' A) = volume.real A := by
    have hv : volume (Neg.neg ⁻¹' A) = volume A := by
      simpa using Real.volume_preimage_mul_left (show (-1 : ℝ) ≠ 0 by norm_num) A
    exact congrArg ENNReal.toReal hv
  rw [hr] at h
  change C < volume.real U
  linarith only [hlen,h,measureReal_union_le (μ := volume) U B,hb]

#print axioms band_transfer
end HilbertPolya.Spectral
