import Spectral.DiskError
import Spectral.DiskSum
import Spectral.DiskTail

/-! Exhaust the actual Xi parameters. The radius of the finite divisor
grows with the rectangle. Its nonuniform tail is controlled separately. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology
open scoped Real

theorem roots_exhaust : Tendsto roots atTop atTop := by
  have hm : Monotone roots := by
    intro a b hab z hz
    exact (mem_roots z b).mpr (by linarith [(mem_roots z a).mp hz])
  apply hm.tendsto_atTop_finset
  exact fun z => ⟨‖z.val‖,(mem_roots z _).mpr (by linarith [norm_nonneg z.val])⟩

variable {q J : ℕ} {T : ℝ}

theorem partial_limit (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    let f := test q J T (T+δ)
    Tendsto (fun R : ℝ => lineIntegral (partialLine f R)) atTop (𝓝 (rightValue f)) := by
  intro f
  have hi : Integrable (rightIntegrand f) := (arithmetic_line hq hT J δ).1
  have hj (R : ℝ) : Integrable (partialLine f R) := (disk_sum hq hT δ R).1
  obtain ⟨A,b,hA,hb,h⟩ := even_strip (J := J) hq hT δ
  have ht := trunc_tail (partialLine f) hj A b hA hb (by
    filter_upwards [disk_rates 0 b le_rfl hb] with R hR
    intro t
    have he := h 2 ⟨by norm_num,le_rfl⟩ t
    rw [even_right] at he
    rw [partialLine,norm_mul]
    exact mul_le_mul he ((principal_norm R t).trans hR.1) (norm_nonneg _) (by positivity))
  have hu : Tendsto (fun R : ℝ => ∫ t in -R..R, rightIntegrand f t)
      atTop (𝓝 (∫ t, rightIntegrand f t)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hv := (hu.sub (remainder_limit (J := J) hq hT δ)).add ht
  rw [sub_zero,add_zero] at hv
  have hl : Tendsto (fun R : ℝ => ∫ t, partialLine f R t)
      atTop (𝓝 (∫ t, rightIntegrand f t)) := by
    refine hv.congr (fun R => ?_)
    change (∫ t in -R..R, rightIntegrand f t) -
      (∫ t in -R..R, rightIntegrand f t - partialLine f R t) +
      ((∫ t, partialLine f R t) - ∫ t in -R..R, partialLine f R t) = _
    rw [intervalIntegral.integral_sub hi.intervalIntegrable (hj R).intervalIntegrable]
    abel
  exact hl.div_const (2*(π:ℂ))

theorem spectral_line (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    spectralLine (test q J T (T+δ)) := by
  have hs := (converges_test Xi_count hq hT J δ).spectral.hasSum
  refine tendsto_nhds_unique (hs.comp roots_exhaust) ((partial_limit hq hT J δ).congr ?_)
  intro R
  exact (disk_sum hq hT δ R).2

theorem gaussian_weil (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) :
    let f := test q J T (T+δ)
    admissible f ∧ Converges f ∧ WeilEquality f :=
  ⟨test_admissible hq hT _,converges_test Xi_count hq hT J δ,
    (weil_iff_spectral hq hT J δ).mpr (spectral_line hq hT J δ)⟩

theorem gaussian_identity (hq : q.Prime) (J : ℕ) :
    GaussianIdentity gammaWeight XiZeros XiOrder q J :=
  identity_of_line hq J fun _ hT δ => spectral_line hq hT J δ

theorem expansion (hq : q.Prime) (J : ℕ) :
    ExpansionBound XiZeros XiOrder q J :=
  expansion_of_identity hq gamma_integrable (gaussian_identity hq J)

#check gaussian_weil
#check expansion
#print axioms roots_exhaust
#print axioms partial_limit
#print axioms spectral_line
#print axioms gaussian_weil
#print axioms gaussian_identity
#print axioms expansion
end HilbertPolya.Spectral.PrimeBands
