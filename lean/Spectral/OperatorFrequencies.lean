import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Spectral.OperatorUnitary
import Spectral.OperatorBlock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Exact Gram inputs for the finite projection in paper/powers.tex §4. -/
set_option autoImplicit false
noncomputable section
open Filter Topology

namespace HilbertPolya.Spectral.Translation.Frequencies
variable {ι : Type*}

theorem transform (u : ℝ) (z : ℂ) (hz : |z.im| < 1) :
    jet 0 z hz (symmTranslate Theta.K u) =
      Complex.cos (u*z) * Arithmetic.Xi z := by
  have hj (a : X) : jet 0 z hz a = fourier a z := by simp [jet_apply, fourier]
  rw [symmTranslate, map_smul, map_add, hj, hj, fourier_translate, fourier_translate,
    fourier_K, smul_eq_mul, Complex.cos, Complex.ofReal_neg,
    show Complex.I*(u:ℂ)*z = (u:ℂ)*z*Complex.I by ring,
    show Complex.I*(-(u:ℂ))*z = -((u:ℂ)*z)*Complex.I by ring]
  ring

private def wave (u : ι → ℝ) (s : Finset ι) (c : ι → ℂ) (z : ℂ) :=
  ∑ i ∈ s, c i * Complex.cos (u i*z)

private theorem second (u : ι → ℝ) (s : Finset ι) (c : ι → ℂ) :
    deriv (deriv (wave u s c)) = wave u s (fun i => -c i * (u i : ℂ)^2) := by
  let d := fun z : ℂ => ∑ i ∈ s, (-c i * u i) * Complex.sin (u i*z)
  have h (z : ℂ) : HasDerivAt (wave u s c) (d z) z := by
    unfold wave d
    apply HasDerivAt.fun_sum
    intro i _
    convert ((hasDerivAt_id' z).const_mul (u i : ℂ)).ccos.const_mul (c i) using 1
    ring
  rw [deriv_eq h]
  apply deriv_eq
  intro z
  unfold d wave
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_id' z).const_mul (u i : ℂ)).csin.const_mul (-c i * u i) using 1
  ring

private theorem unique (u : ι → ℝ) (hu : Function.Injective u) (hn : ∀ i, 0 ≤ u i)
    (s : Finset ι) (c : ι → ℂ) (h : wave u s c =ᶠ[𝓝 0] (fun _ => 0)) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    have hd := h.deriv.deriv
    rw [second] at hd
    let b := fun i => c i * ((u a : ℂ)^2 - (u i : ℂ)^2)
    have hb : wave u s b =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [h,hd] with z hz hz'
      simp only [wave, Finset.sum_insert ha, deriv_const'] at hz hz'
      unfold wave b
      rw [show (fun i => c i * ((u a : ℂ)^2 - (u i : ℂ)^2) * Complex.cos (u i*z)) =
        (fun i => (u a : ℂ)^2 * (c i * Complex.cos (u i*z)) +
          (-c i * (u i : ℂ)^2) * Complex.cos (u i*z)) by funext i; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination (u a : ℂ)^2 * hz + hz'
    have hs (i) (hi : i ∈ s) : c i = 0 := by
      refine (mul_eq_zero.mp (ih b hb i hi)).resolve_right (sub_ne_zero.mpr ?_)
      intro he
      have he' : (u a)^2 = (u i)^2 := by exact_mod_cast he
      have : u a = u i := by nlinarith [hn a, hn i]
      exact ha ((hu this).symm ▸ hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have h0 := h.eq_of_nhds
      simpa [wave, Finset.sum_insert ha, Finset.sum_eq_zero hs] using h0
    · exact hs i hi

theorem independent (u : ι → ℝ) (hu : Function.Injective u) (hn : ∀ i, 0 ≤ u i) :
    LinearIndependent ℂ (fun i => symmTranslate Theta.K (u i)) := by
  apply linearIndependent_iff'.mpr
  intro s c h
  apply unique u hu hn s c
  have h0 : Arithmetic.Xi 0 ≠ 0 := by
    intro e
    have hp := Theta.Xi_zero_re_pos
    rw [e, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have hX := (Arithmetic.analyticAt_Xi 0).continuousAt.eventually_ne h0
  have hstrip : ∀ᶠ z : ℂ in 𝓝 0, |z.im| < 1 :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds (by simp)
  filter_upwards [hX,hstrip] with z hx hz
  have e := congrArg (jet 0 z hz) h
  simp only [map_sum, map_smul, transform, smul_eq_mul, map_zero, ← mul_assoc,
    ← Finset.sum_mul] at e
  exact (mul_eq_zero.mp e).resolve_right hx

theorem shifts_continuous (u : ι → ℝ) :
    Continuous (fun g : X => fun i => symmTranslate g (u i)) := by
  apply continuous_pi
  intro i
  exact (((τ (u i)).continuous).add (τ (-u i)).continuous).const_smul ((2:ℂ)⁻¹)

theorem gram_stable [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (hu : Function.Injective u) (hn : ∀ i, 0 ≤ u i) :
    ∀ᶠ g in 𝓝 Theta.K, (Matrix.gram ℂ (fun i => symmTranslate g (u i))).det ≠ 0 := by
  filter_upwards [(shifts_continuous u).continuousAt.eventually (independent u hu hn).eventually]
    with g hg
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hg

#check shifts_continuous
#print axioms shifts_continuous
#check gram_stable
#print axioms gram_stable
#check transform
#print axioms transform
#check independent
#print axioms independent
end HilbertPolya.Spectral.Translation.Frequencies
