import Spectral.ThetaWindow

/-! The display limit plays no role here. All log endpoints are frozen
before taking x to zero from above. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real
open scoped Topology

namespace ThetaWindow

theorem move (s : ℝ) : Tendsto (fun x => s - log x) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (s-b))]
    with x hx
  linarith

theorem window (h : Tendsto total atTop (𝓝 1)) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (logMass (Ioc a b) 0) (𝓝[>] 0) (𝓝 (b-a)) := by
  have hi : Tendsto (fun x => ∫ s in Icc a b, total (s-log x)) (𝓝[>] 0)
      (𝓝 (∫ _s in Icc a b, (1:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => (total_integrable a b x).aestronglyMeasurable
    · obtain ⟨M,hM⟩ := eventually_atTop.1 (h.norm.eventually
        (gt_mem_nhds (show ‖(1:ℝ)‖ < 2 by norm_num)))
      filter_upwards [(move a).eventually (eventually_ge_atTop M)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hM (s-log x) (hx.trans (sub_le_sub_right hs.1 _))).le
    · exact integrableOn_const measure_Icc_lt_top.ne
    · exact Eventually.of_forall fun s => h.comp (move s)
  have hsum := ((h.comp (move b)).sub (h.comp (move a))).add hi
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab),
    smul_eq_mul,mul_one,sub_self,zero_add] at hsum
  exact hsum.congr (fun x => (summation hab x).symm)

theorem mass_mono {I J : Set ℝ} {b : ℝ} (h : I ⊆ J) (upper : J ⊆ Iic b) (x : ℝ) :
    logMass I 0 x ≤ logMass J 0 x := by
  obtain ⟨N,hn⟩ := exists_nat_gt (exp (b-log x-0))
  rw [mass_finite (fun _ hx => show _ ≤ b from upper (h hx)) _ _ hn,
    mass_finite (fun _ hx => show _ ≤ b from upper hx) _ _ hn]
  apply Finset.sum_le_sum
  intro p _
  split
  next hm => rw [ite_eq_left ⟨hm.1,h hm.2⟩]
  next =>
    split
    next hp => exact nonnegative_weight hp.1
    next => exact le_rfl

theorem intervals (h : Tendsto total atTop (𝓝 1)) : IntervalMass := by
  intro a b
  by_cases hab : a ≤ b
  · rw [max_eq_left (sub_nonneg.mpr hab)]
    apply tendsto_order.mpr
    constructor
    · intro t ht
      filter_upwards [(window h hab).eventually (lt_mem_nhds ht)] with x hx
      exact hx.trans_le (mass_mono Ioc_subset_Icc_self Icc_subset_Iic_self x)
    · intro t ht
      let c := (a + (b-t))/2
      have hca : c < a := by unfold c; linarith
      have hct : b-c < t := by unfold c; linarith
      filter_upwards [(window h (hca.le.trans hab)).eventually (gt_mem_nhds hct)] with x hx
      exact lt_of_le_of_lt (mass_mono
        (show Icc a b ⊆ Ioc c b from fun _ hy => ⟨hca.trans_le hy.1,hy.2⟩)
        (fun _ hy => hy.2) x) hx
  · have he : logMass ∅ 0 = fun _ => 0 := by funext x; simp [logMass]
    rw [Icc_eq_empty_of_lt (lt_of_not_ge hab),he,max_eq_right (by linarith)]
    exact tendsto_const_nhds

#check intervals
#print axioms move
#print axioms window
#print axioms mass_mono
#print axioms intervals
end ThetaWindow
end HilbertPolya.Spectral.PrimeBands
