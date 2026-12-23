import Spectral.OperatorStart
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.DenseEmbedding

/-! Strong continuity of the translation group in the original Hilbert norm. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace HilbertPolya.Spectral.Translation

instance locallyFinite : IsLocallyFiniteMeasure μ :=
  IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume)
    (show Continuous (fun x : ℝ => 2 * Real.cosh (2*x)) by fun_prop)

private theorem tendsto_compact {a : ℝ → ℂ} (hs : HasCompactSupport a) (hc : Continuous a)
    {g : X} (ha : g =ᵐ[μ] a) : Tendsto (fun u => τ u g) (𝓝 0) (𝓝 g) := by
  let S := (fun p : ℝ × ℝ => p.1 + p.2) '' (tsupport a ×ˢ Set.Icc (-1 : ℝ) 1)
  have hS : IsCompact S := (hs.prod isCompact_Icc).image (by fun_prop)
  let b : X := indicatorConstLp 2 hS.measurableSet hS.measure_ne_top (1 : ℂ)
  have hb : b =ᵐ[μ] S.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨c, hc₀, hcε⟩ := exists_pos_mul_lt he ‖b‖
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hc) c hc₀
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ zero_lt_one)] with u hu
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at hu
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul (c := c) (g := b) ?_)
    ((mul_comm c ‖b‖).trans_lt hcε)
  filter_upwards [Lp.coeFn_sub (τ u g) g, translate_rep u ha, ha, hb] with x hsub hx hx' hbx
  rw [hsub, Pi.sub_apply, hx, hx', hbx]
  by_cases xS : x ∈ S
  · rw [Set.indicator_of_mem xS, norm_one, mul_one, ← dist_eq_norm]
    exact (hmod (show dist (x-u) x < δ by simpa [Real.dist_eq] using hu.1)).le
  · have h₁ : x-u ∉ tsupport a := fun h => xS
      ⟨(x-u,u), ⟨h, abs_le.mp hu.2.le⟩, sub_add_cancel x u⟩
    have h₂ : x ∉ tsupport a := fun h => xS
      ⟨(x,0), ⟨h, by norm_num⟩, add_zero x⟩
    rw [image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂,
      sub_zero, norm_zero]
    exact mul_nonneg hc₀.le (norm_nonneg _)

theorem tendsto_translate_zero (g : X) : Tendsto (fun u => τ u g) (𝓝 0) (𝓝 g) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt he (Real.exp 1 + 2)
  obtain ⟨a, hs, hga, hc, hm⟩ := (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'
  let z := hm.toLp a
  have hz : dist g z ≤ δ := by
    have hed : edist g z ≤ ENNReal.ofReal δ := by
      simpa only [Lp.toLp_coeFn] using
        ((Lp.edist_toLp_toLp _ _ (Lp.memLp g) hm).trans_le hga)
    rw [Lp.dist_edist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hlim : Tendsto (fun u => τ u z) (𝓝 0) (𝓝 z) :=
    tendsto_compact hs hc hm.coeFn_toLp
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one,
    Metric.tendsto_nhds.mp hlim δ hδ] with u hu hnear
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
  have hfirst : dist (τ u g) (τ u z) ≤ Real.exp 1 * δ := by
    rw [dist_eq_norm, ← map_sub]
    exact (τ u).le_of_opNorm_le_of_le
      ((norm_translate u).trans (Real.exp_le_exp.mpr hu.le)) (by rwa [← dist_eq_norm])
  refine (dist_triangle4 _ (τ u z) z _).trans_lt ?_
  rw [dist_comm z g]
  linarith

theorem continuous_translate (g : X) : Continuous (fun u => τ u g) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have h : Tendsto (fun u : ℝ => u-v) (𝓝 v) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 v)).sub_const v
  simpa only [ContinuousAt, Function.comp_def, translate_add, sub_add_cancel] using
    (tendsto_translate_zero (τ v g)).comp h

theorem continuous_U (K : X) (y : Y K) : Continuous (fun u => U K u y) := by
  obtain ⟨g, rfl⟩ := q_surj K y
  exact (q K).continuous.comp (continuous_translate g)

/-- The vectors used to project off the exact kernel in the finite construction. -/
def symmTranslate (K : X) (u : ℝ) : X :=
  (2 : ℂ)⁻¹ • (τ u K + τ (-u) K)

def rationalSpan (K : X) : Submodule ℂ X :=
  (Submodule.span ℂ (Set.range fun t : {t : ℚ // 0 ≤ t} =>
    symmTranslate K (t.val : ℝ))).topologicalClosure

private theorem symm_mem (K : X) (u : ℝ) : symmTranslate K u ∈ rationalSpan K := by
  have hcont : Continuous (fun v : ℝ => symmTranslate K |v|) :=
    (((continuous_translate K).comp (show Continuous (fun v : ℝ => |v|) from continuous_abs)).add
      ((continuous_translate K).comp continuous_abs.neg)).const_smul ((2 : ℂ)⁻¹)
  have ha : symmTranslate K |u| ∈ rationalSpan K := by
    refine Rat.denseRange_cast.induction_on (p := fun v : ℝ =>
      symmTranslate K |v| ∈ rationalSpan K) u ?_ ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage hcont
    · intro t
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨⟨|t|, abs_nonneg _⟩, by simp⟩
  rcases le_total 0 u with hu | hu
  · rwa [abs_of_nonneg hu] at ha
  · simpa only [abs_of_nonpos hu, symmTranslate, neg_neg, add_comm] using ha

/-- Exact dense span at the M stage. No finite Euler truncation is involved. -/
theorem rationalSpan_eq {K : X} (hK : reflect K = K) :
    rationalSpan K = I K ⊓ (reflect - ContinuousLinearMap.id ℂ X).ker := by
  let P : X →L[ℂ] X := (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ X + reflect)
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨t, rfl⟩
      refine ⟨(I K).smul_mem _ ((I K).add_mem (orbit_mem _ _) (orbit_mem _ _)), ?_⟩
      change reflect (symmTranslate K _) - symmTranslate K _ = 0
      rw [sub_eq_zero, symmTranslate, map_smul, map_add, reflect_translate,
        reflect_translate, hK, neg_neg, add_comm]
    · exact (closedI K).inter (reflect - ContinuousLinearMap.id ℂ X).isClosed_ker
  · have hP : I K ≤ (rationalSpan K).comap P.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨u, rfl⟩
        change (2 : ℂ)⁻¹ • (τ u K + reflect (τ u K)) ∈ rationalSpan K
        rw [reflect_translate, hK]
        exact symm_mem K u
      · exact (Submodule.isClosed_topologicalClosure _).preimage P.continuous
    intro g hg
    have hfix : reflect g = g := sub_eq_zero.mp hg.2
    have hp : (2 : ℂ)⁻¹ • (g + reflect g) ∈ rationalSpan K := hP hg.1
    rwa [hfix, ← two_smul ℂ g, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hp

#check tendsto_translate_zero
#print axioms tendsto_translate_zero
#check continuous_translate
#print axioms continuous_translate
#check continuous_U
#print axioms continuous_U

#check rationalSpan_eq
#print axioms rationalSpan_eq

end HilbertPolya.Spectral.Translation
