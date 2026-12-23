import Spectral.PrescribedDetection
import Spectral.PrimeTrace
import Spectral.PoleEstimate
import Spectral.ArchEstimate

/-! Gaussian specialization of the arithmetic trace. G includes the factor
1/(2π). The identity below is an input, not a positivity hypothesis.
Identifying the actual Xi data and proving the trace formula remain open. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open Filter Set MeasureTheory

def GaussianIdentity (G : ℝ → ℝ) (Z : Set ℂ) (m : ℂ → ℕ) (q J : ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ δ : ℝ,
    let a := gaussianTerm (fun _ => 1) (bandVariance J) (Real.log q) T δ
    Summable (fun t : Z => gaussianTerm m (bandVariance J) (Real.log q) T δ t) ∧
    Integrable (fun t : ℝ => G t * (a t).re) ∧
    (∑' t : Z, gaussianTerm m (bandVariance J) (Real.log q) T δ t).re =
      (a (Complex.I/2)).re + (a (-Complex.I/2)).re +
        (∫ t : ℝ, G t * (a t).re) - Powers.trace q J T (T+δ)

variable {Z : Set ℂ} {m : ℂ → ℕ} {G : ℝ → ℝ} {p q J : ℕ}

theorem expansion_of_identity (hq : q.Prime)
    (hg : Integrable (fun t => |G t| * Real.exp (-(t^2)/2)))
    (hw : GaussianIdentity G Z m q J) :
    ExpansionBound Z m q J := by
  intro d D _
  obtain ⟨A,hA,ha⟩ := arch_estimate hg hq J d D
  obtain ⟨B,hB,hb⟩ := pole_estimate hq J d D
  obtain ⟨C,hC,hc⟩ := Powers.uniform_trace hq J d D
  refine ⟨A+B+C, by positivity, ?_⟩
  filter_upwards [ha,hb,hc,eventually_gt_atTop 0] with T h₁ h₂ h₃ hT
  intro δ hδ
  have he := (hw T hT δ).2.2
  rw [main_pole] at he
  have hpoly : 1 ≤ (1+T)^2 := one_le_pow₀ (by linarith)
  have ha' := (h₁ δ hδ).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hA hpoly) (Real.exp_pos _).le)
  have hb' := (h₂ δ hδ).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hB hpoly) (Real.exp_pos _).le)
  have hc' := (h₃ δ hδ).2.2
  rw [he,abs_le]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha'
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb'
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc'
  constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂,hc₁,hc₂]

theorem detection_of_identity (data : SpectrumData Z m)
    (hg : Integrable (fun t => |G t| * Real.exp (-(t^2)/2)))
    (hp : p.Prime) (hq : q.Prime) (hp' : 1000000 < p) (hq' : 1000000 < q) (hne : p ≠ q)
    (common : ∀ N : ℕ, ∃ J : ℕ, N ≤ J ∧ LengthBound J hp hp' ∧ LengthBound J hq hq' ∧
      GaussianIdentity G Z m p J ∧ GaussianIdentity G Z m q J) :
    (∀ z ∈ Z, z.im = 0) ∧
    (∀ z : ℂ, Nonempty (SignedFiber (@radialPair Z m) z) ↔ z ∈ Z) ∧
    (∀ z ∈ Z, Nonempty (SignedFiber (@radialPair Z m) z ≃ Fin (m z))) := by
  apply prescribed_detection data hp hq hp' hq' hne
  intro N
  obtain ⟨J,hJ,lp,lq,ep,eq⟩ := common N
  exact ⟨J,hJ,lp,lq,expansion_of_identity hp hg ep,expansion_of_identity hq hg eq⟩

#check GaussianIdentity
#check detection_of_identity
#print axioms expansion_of_identity
#print axioms detection_of_identity
end HilbertPolya.Spectral.PrimeBands
