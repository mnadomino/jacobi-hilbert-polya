import Spectral.OperatorFrequencies
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Instances.Matrix

/-! Norm convergence at fixed rank, then strong convergence of the exact cuts. -/
set_option autoImplicit false
noncomputable section
open Filter Topology InnerProductSpace

namespace HilbertPolya.Spectral.Translation.Frequencies
variable {ι : Type*} [Fintype ι]

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def space (v : ι → V) := Submodule.span ℂ (Set.range v)

instance finite_space (v : ι → V) : FiniteDimensional ℂ (space v) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range v)

def cut (v : ι → V) : V →L[ℂ] V := 1 - (space v).starProjection

section
variable [DecidableEq ι]

private def form (A : Matrix ι ι ℂ) (v : ι → V) : V →L[ℂ] V :=
  ∑ i, ∑ j, A i j • rankOne ℂ (v i) (v j)

omit [DecidableEq ι] in
private theorem apply_form (A : Matrix ι ι ℂ) (v : ι → V) (x : V) :
    form A v x = ∑ i, (A.mulVec (fun j => inner ℂ (v j) x)) i • v i := by
  simp only [form, sum_apply, smul_apply,
    rankOne_apply, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]

private theorem formula {v : ι → V} (hv : LinearIndependent ℂ v) :
    (space v).starProjection = form (Matrix.gram ℂ v)⁻¹ v := by
  let A := Matrix.gram ℂ v
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv)
  apply ContinuousLinearMap.ext
  intro x
  rw [apply_form]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · intro w hw
    change w ∈ Submodule.span ℂ (Set.range v) at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,rfl⟩ := hw
      rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero, inner_sum]
      let b := fun j => inner ℂ (v j) x
      have h : A.mulVec (A⁻¹.mulVec b) = b := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ha, Matrix.one_mulVec]
      refine (congrFun h i).symm.trans ?_
      exact Finset.sum_congr rfl fun j _ => by
        rw [inner_smul_right, mul_comm]
        rfl
    | zero => exact inner_zero_right _
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul a w _ hw => rw [inner_smul_right, hw, mul_zero]

omit [DecidableEq ι] [Fintype ι] in
private theorem continuous_rank (i j : ι) :
    Continuous (fun w : ι → V => rankOne ℂ (w i) (w j)) := by
  have hh : Continuous (fun w : ι → V => ContinuousLinearMap.smulRightL ℂ V V (innerSL ℂ (w j)) (w i)) :=
    ((ContinuousLinearMap.smulRightL ℂ V V).continuous.comp
      ((innerSL ℂ).continuous.comp (continuous_apply j))).clm_apply (continuous_apply i)
  exact hh

set_option maxHeartbeats 350000 in
theorem continuous_cut {v : ι → V} (hv : LinearIndependent ℂ v) : ContinuousAt cut v := by
  have hm : Continuous (fun w : ι → V => Matrix.gram ℂ w) :=
    continuous_matrix fun i j => by
      change Continuous (fun w : ι → V => inner ℂ (w i) (w j))
      exact (continuous_apply i).inner (continuous_apply j)
  have hi : ContinuousAt (fun w : ι → V => (Matrix.gram ℂ w)⁻¹) v := by
    refine (continuousAt_matrix_inv _ ?_).comp hm.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv)
  have hf : ContinuousAt (fun w : ι → V => 1 - form (Matrix.gram ℂ w)⁻¹ w) v := by
    apply continuousAt_const.sub
    have hc : Continuous (fun p : Matrix ι ι ℂ × (ι → V) => form p.1 p.2) := by
      unfold form
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact (continuous_fst.matrix_elem i j).smul
        ((continuous_rank i j).comp continuous_snd)
    have hpair : ContinuousAt (fun w : ι → V => ((Matrix.gram ℂ w)⁻¹,w)) v := hi.prodMk continuousAt_id
    have hresult := hc.continuousAt.comp hpair
    exact hresult
  exact hf.congr (hv.eventually.mono fun w hw => by simp only [cut, formula hw])

end

end

theorem fixed_rank (u : ι → ℝ) (hu : Function.Injective u) (hn : ∀ i, 0 ≤ u i)
    {α : Type*} {l : Filter α} {g : α → X} (hg : Tendsto g l (𝓝 Theta.K)) :
    Tendsto (fun a => cut (fun i => symmTranslate (g a) (u i))) l
      (𝓝 (cut (fun i => symmTranslate Theta.K (u i)))) := by
  classical
  exact (continuous_cut (independent u hu hn)).tendsto.comp
    (((shifts_continuous u).tendsto _).comp hg)

abbrev Shift := {r : ℚ // 0 ≤ r}
def family (u : ℕ → Shift) (n : ℕ) (i : Fin n) := symmTranslate Theta.K (u i).val

theorem increasing (u : ℕ → Shift) :
    Monotone (fun n => space (family u n)) := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.castLE h i,rfl⟩

theorem exhaustion {u : ℕ → Shift} (hu : Function.Surjective u) :
    (⨆ n, space (family u n)).topologicalClosure = rationalSpan Theta.K := by
  unfold rationalSpan
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro n
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    obtain ⟨n,rfl⟩ := hu t
    apply (le_iSup (fun m => space (family u m)) (n+1))
    exact Submodule.subset_span ⟨⟨n,Nat.lt_succ_self n⟩,rfl⟩

instance complete_rational (K : X) : CompleteSpace (rationalSpan K) := by
  unfold rationalSpan
  infer_instance

private theorem proj_congr {A B : Submodule ℂ X} [A.HasOrthogonalProjection]
    [B.HasOrthogonalProjection] (e : A = B) : A.starProjection = B.starProjection := by
  subst B
  rfl

theorem strong {u : ℕ → Shift} (hu : Function.Surjective u) (x : X) :
    Tendsto (fun n => cut (family u n) x) atTop
      (𝓝 (x - (rationalSpan Theta.K).starProjection x)) := by
  have h := Submodule.starProjection_tendsto_closure_iSup _ (increasing u) x
  rw [proj_congr (exhaustion hu)] at h
  exact tendsto_const_nhds.sub h

#check continuous_cut
#print axioms continuous_cut
#check fixed_rank
#print axioms fixed_rank
#check increasing
#print axioms increasing
#check exhaustion
#print axioms exhaustion
#check strong
#print axioms strong
end HilbertPolya.Spectral.Translation.Frequencies
