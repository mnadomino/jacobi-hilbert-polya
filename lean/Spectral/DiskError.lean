import Spectral.DiskQuotient
import Spectral.DiskScale
import Spectral.DiskEdges
import Spectral.DiskRates
import Spectral.DiskHarnack
import Spectral.DiskRectangle

/-! Apply the finite rectangle to the quotient, so no separation from
individual roots is needed on the horizontal edges. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology

theorem control_quotient (b : ℝ) (hb : 0 < b) :
    ∀ᶠ R : ℝ in atTop, ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧ (∀ w, xi w = removed R w * g w) ∧
      ∀ w : ℂ, ‖w‖ ≤ 2*R → g w ≠ 0 ∧ ‖logDeriv g w‖ ≤ Real.exp (b/2*R^2) := by
  obtain ⟨C,hC,outer⟩ := quotient_outer
  filter_upwards [disk_rates C b hC hb,eventually_ge_atTop 4] with R h hr
  obtain ⟨g,hd,hf,hn⟩ := disk_quotient R hr
  have hl := disk_log_bound g R _ _ hr hd hn (outer R hr g hf) (quotient_center hr hf)
  exact ⟨g,hd,hf,fun w hw => ⟨hn w (by linarith),(hl w hw).trans (Real.exp_le_exp.mpr h.2)⟩⟩

def partialLine (f : ℝ → ℝ) (R t : ℝ) := lineTest f t * principal R (line t)

theorem remainder_limit {q J : ℕ} {T : ℝ} (hq : q.Prime) (hT : 0 < T) (δ : ℝ) :
    let f := test q J T (T+δ)
    Tendsto (fun R : ℝ => ∫ t in -R..R, rightIntegrand f t - partialLine f R t)
      atTop (𝓝 0) := by
  intro f
  obtain ⟨A,b,hA,hb,hs⟩ := even_strip (J := J) hq hT δ
  have hlim : Tendsto (fun R : ℝ => 3*(A*Real.exp (-(b/2)*R^2))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
      (neg_lt_zero.mpr (half_pos hb)))
    simpa only [Function.comp_def,mul_zero] using (he.const_mul A).const_mul (3:ℝ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [control_quotient b hb,eventually_ge_atTop 4] with R h hr
  obtain ⟨g,hd,hf,hg⟩ := h
  let F (w : ℂ) := evenTest f w * logDeriv g w
  have hdiff (w : ℂ) (hw : ‖w‖ ≤ 2*R) : DifferentiableAt ℂ F w :=
    (even_diff (J := J) hq hT δ w).mul
      ((hd.deriv w).div (hd w) (hg w hw).1)
  have bound (a : ℝ) (ha : a ∈ Set.Icc (-1:ℝ) 2) (t : ℝ) (ht : |t| = R) :
      ‖F (vertical a t)‖ ≤ A * Real.exp (-(b/2)*R^2) := by
    have hw : ‖vertical a t‖ ≤ 2*R := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,ht]
      linarith [abs_le.mpr (show -2 ≤ a ∧ a ≤ 2 from ⟨by linarith [ha.1],ha.2⟩)]
    unfold F
    rw [norm_mul]
    refine (mul_le_mul (full_strip hs a ha t) (hg _ hw).2 (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [← sq_abs t,ht,mul_assoc,← Real.exp_add]
    ring_nf
  have e := rect_bound F R _ hr hdiff (edge_reflect hd hf f) bound
  simpa only [F,edge_right hd hf,partialLine] using e

#print axioms control_quotient
#print axioms remainder_limit
end HilbertPolya.Spectral.PrimeBands
