import Spectral.OperatorUnitary
import Spectral.OperatorCore
import Spectral.OperatorTotal

/-! Weighted convolution on the ambient space and the orbit quotient (§2.5). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter

namespace HilbertPolya.Spectral.Translation.Weighted

structure Kernel (f : ℝ → ℂ) : Prop where
  meas : AEStronglyMeasurable f volume
  bound : Integrable (fun t => ‖f t‖ * Real.exp |t|)

namespace Kernel
variable {f : ℝ → ℂ} (h : Kernel f)
include h

theorem integrable (g : X) : Integrable (fun t => f t • τ t g) := by
  refine (h.bound.mul_const ‖g‖).mono'
    (h.meas.smul (continuous_translate g).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((τ t).le_of_opNorm_le (norm_translate t) g) (norm_nonneg _)

theorem estimate (g : X) :
    ‖∫ t, f t • τ t g‖ ≤ (∫ t, ‖f t‖ * Real.exp |t|) * ‖g‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (h.bound.mul_const ‖g‖) (ae_of_all _ fun t => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((τ t).le_of_opNorm_le (norm_translate t) g) (norm_nonneg _)

def conv (h : Kernel f) : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ t, f t • τ t g
      map_add' := fun g k => by
        simp only [map_add, smul_add]
        exact integral_add (h.integrable g) (h.integrable k)
      map_smul' := fun c g => by
        simp only [map_smul, RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun t => smul_comm _ _ _) }
    _ h.estimate

theorem conv_norm : ‖h.conv‖ ≤ ∫ t, ‖f t‖ * Real.exp |t| :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => by positivity) h.estimate

theorem preserves {K g : X} (hg : g ∈ I K) : h.conv g ∈ I K := by
  rw [← q_zero_iff] at hg ⊢
  change q K (∫ t, f t • τ t g) = 0
  rw [← (q K).integral_comp_comm (h.integrable g)]
  simp only [map_smul, ← U_q, hg, map_zero, smul_zero, integral_zero]

def quotient (h : Kernel f) (K : X) : Y K →L[ℂ] Y K :=
  (I K).liftQL (q K ∘L h.conv) fun _ hg => (q_zero_iff K _).mpr (h.preserves hg)

theorem quotient_q (K g : X) : h.quotient K (q K g) = q K (h.conv g) := rfl

theorem multiplier (g : X) {z : ℂ} (hz : |z.im| < 1) :
    fourier (h.conv g) z = (∫ t : ℝ, f t * Complex.exp (Complex.I*z*t)) * fourier g z := by
  have hj (a : X) : jet 0 z hz a = fourier a z := by simp [jet_apply, fourier]
  rw [← hj]
  change jet 0 z hz (∫ t, f t • τ t g) = _
  rw [← (jet 0 z hz).integral_comp_comm (h.integrable g), ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [map_smul, hj, fourier_translate, smul_eq_mul, mul_right_comm Complex.I, mul_assoc (f t)]

theorem swap {b : ℝ → ℂ} (hb : Kernel b) {F B : X}
    (hf : F =ᵐ[volume] f) (he : B =ᵐ[volume] b) : h.conv B = hb.conv F := by
  apply fourier_real_injective
  funext t
  have ht : |(t : ℂ).im| < 1 := by simp
  change fourier (h.conv B) t = fourier (hb.conv F) t
  rw [h.multiplier B ht, hb.multiplier F ht]
  have e₁ : fourier F t = ∫ u : ℝ, f u * Complex.exp (Complex.I*t*u) :=
    integral_congr_ae (hf.mul (EventuallyEq.rfl))
  have e₂ : fourier B t = ∫ u : ℝ, b u * Complex.exp (Complex.I*t*u) :=
    integral_congr_ae (he.mul (EventuallyEq.rfl))
  rw [← e₁, ← e₂, mul_comm]

theorem range_orbit {F : X} (hf : F =ᵐ[volume] f) (g : X) : h.conv g ∈ I F := by
  refine closure_minimal (t := h.conv ⁻¹' (I F : Set X)) ?_
    ((Submodule.isClosed_topologicalClosure _).preimage h.conv.continuous) (dense_smoothVectors g)
  · intro B hB
    change h.conv B ∈ I F
    obtain ⟨b,he,hs,hc⟩ := mem_smoothVectors.mp hB
    have hb : Kernel b := by
      refine ⟨hc.continuous.aestronglyMeasurable, ?_⟩
      exact (hc.continuous.norm.mul (by fun_prop : Continuous (fun t : ℝ => Real.exp |t|))).integrable_of_hasCompactSupport
        ((hs.norm).mul_right)
    rw [h.swap hb hf (he.filter_mono (ae_mono volume_le_μ))]
    exact hb.preserves (show F ∈ I F by simpa only [translate_zero] using orbit_mem F 0)

end Kernel

theorem theta : Kernel (fun t => (Theta.kernel t : ℂ)) := by
  refine ⟨(Complex.continuous_ofReal.comp Theta.continuous_kernel).aestronglyMeasurable, ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Theta.kernel_pos _), one_mul,
    mul_one, mul_comm] using Theta.integrable_exp_kernel 1

theorem kernel_zero (g : X) :
    q Theta.K (∫ t : ℝ, (Theta.kernel t : ℂ) • τ t g) = 0 :=
  (q_zero_iff _ _).mpr (theta.range_orbit Theta.K_volume g)

#check Kernel.integrable
#print axioms Kernel.integrable
#check Kernel.conv_norm
#print axioms Kernel.conv_norm
#check Kernel.preserves
#print axioms Kernel.preserves
#check Kernel.quotient_q
#print axioms Kernel.quotient_q
#check Kernel.multiplier
#print axioms Kernel.multiplier
#check Kernel.swap
#print axioms Kernel.swap
#check Kernel.range_orbit
#print axioms Kernel.range_orbit
#check theta
#print axioms theta
#check kernel_zero
#print axioms kernel_zero
end HilbertPolya.Spectral.Translation.Weighted
