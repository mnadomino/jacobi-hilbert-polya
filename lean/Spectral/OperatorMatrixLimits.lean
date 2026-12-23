import Spectral.OperatorSection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The two inner limits before taking the positive root. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology InnerProductSpace

namespace HilbertPolya.Spectral.Translation.OperatorMatrixLimits
open Frequencies OperatorSection OperatorKernelInv OperatorTruncation

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {α : Type*} {l : Filter α}

set_option maxHeartbeats 600000 in
theorem finite [FiniteDimensional ℂ V] {T : α → V →L[ℂ] V} {A : V →L[ℂ] V}
    (h : ∀ x, Tendsto (fun i => T i x) l (𝓝 (A x))) : Tendsto T l (𝓝 A) := by
  let e := stdOrthonormalBasis ℂ V
  have he (W : V →L[ℂ] V) : (∑ i, rankOne ℂ (W (e i)) (e i)) = W := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sum_apply]
    simp only [rankOne_apply]
    simpa only [map_sum, map_smul] using congrArg W (e.sum_repr' x)
  have ht (i : Fin (Module.finrank ℂ V)) :
      Tendsto (fun j => rankOne ℂ (T j (e i)) (e i)) l (𝓝 (rankOne ℂ (A (e i)) (e i))) :=
    ((ContinuousLinearMap.smulRightL ℂ V V (innerSL ℂ (e i))).continuous.tendsto _).comp (h (e i))
  simpa only [he] using tendsto_finsetSum Finset.univ (fun i _ => ht i)

theorem apply_limit {T : α → V →L[ℂ] V} {A : V →L[ℂ] V}
    (h : Tendsto T l (𝓝 A)) {x : α → V} {y : V} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => T i (x i)) l (𝓝 (A y)) := by
  have hc : Continuous (fun p : (V →L[ℂ] V) × V => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (h.prodMk_nhds hx)

theorem strong_apply {T : α → V →L[ℂ] V} {A : V →L[ℂ] V}
    (h : ∀ y, Tendsto (fun i => T i y) l (𝓝 (A y))) (hb : ∀ i z, ‖T i z‖ ≤ ‖z‖)
    {x : α → V} {y : V} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => T i (x i)) l (𝓝 (A y)) := by
  have hz : Tendsto (fun i => T i (x i - y)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun i => norm_nonneg _) (fun i => hb i _)
      (tendsto_iff_norm_sub_tendsto_zero.mp hx)
  simpa only [map_sub, sub_add_cancel, zero_add] using hz.add (h y)

def NormLimit (T : α → V →L[ℂ] V) (f : Filter α) (A : V →L[ℂ] V) := Tendsto T f (𝓝 A)

end

abbrev Shifts := ℕ → Shift

def cutoff (u : Shifts) (m : ℕ) (L : ℝ) : X →L[ℂ] X :=
  cut (fun i : Fin m => symmTranslate (KL_vector L) (u i).val)

def exactCut (u : Shifts) (m : ℕ) : X →L[ℂ] X := cut (family u m)

theorem cut_limit {u : Shifts} (hu : Function.Injective u) (m : ℕ) :
    Tendsto (cutoff u m) atTop (𝓝 (exactCut u m)) := by
  apply fixed_rank (fun i : Fin m => ((u i).val : ℝ)) _ _ KL_X
  · intro i j he
    exact Fin.ext (hu (Subtype.ext (Rat.cast_injective he)))
  · intro i
    exact_mod_cast (u i).property

theorem contract (u : Shifts) (m : ℕ) (x : X) : ‖exactCut u m x‖ ≤ ‖x‖ := by
  unfold exactCut Frequencies.cut
  rw [← Submodule.starProjection_orthogonal']
  exact Submodule.norm_starProjection_apply_le _ _

variable (S : Submodule ℂ E) [FiniteDimensional ℂ S]

def incl : S →L[ℂ] X := fixed.subtypeL ∘L S.subtypeL
def back : X →L[ℂ] S := S.orthogonalProjectionOnto ∘L fixed.orthogonalProjectionOnto

def matrix (u : Shifts) (m : ℕ) (L : ℝ) : S →L[ℂ] S :=
  back S ∘L cutoff u m L ∘L (vL_kernel L).conv ∘L cutoff u m L ∘L incl S

def middle (u : Shifts) (m : ℕ) : S →L[ℂ] S :=
  back S ∘L exactCut u m ∘L weighted_v.conv ∘L exactCut u m ∘L incl S

def target : S →L[ℂ] S := S.orthogonalProjectionOnto ∘L B ∘L S.subtypeL

set_option maxHeartbeats 600000 in
theorem first {u : Shifts} (hu : Function.Injective u) (m : ℕ) :
    NormLimit (V := ↥S) (matrix S u m) atTop (middle S u m) := by
  unfold NormLimit
  apply finite (V := ↥S)
  intro x
  have h := cut_limit hu m
  exact ((back S).continuous.tendsto _).comp
    (apply_limit h (apply_limit vL_conv_limit (apply_limit h (tendsto_const_nhds (x := incl S x)))))

set_option maxHeartbeats 600000 in
theorem second {u : Shifts} (hu : Function.Surjective u) :
    NormLimit (V := ↥S) (middle S u) atTop (target S) := by
  unfold NormLimit
  apply finite (V := ↥S)
  intro x
  have h (z : E) : Tendsto (fun m => exactCut u m z.val) atTop (𝓝 (Q z).val) := by
    rw [Q_val]
    exact strong hu z.val
  have hc : Tendsto (fun m => weighted_v.conv (exactCut u m x.val.val)) atTop
      (𝓝 (C (Q x.val)).val) := (weighted_v.conv.continuous.tendsto _).comp (h x.val)
  have hs : Tendsto (fun m => exactCut u m (weighted_v.conv (exactCut u m x.val.val)))
      atTop (𝓝 (B x.val).val) := by
    have hz : Tendsto (fun m => exactCut u m (weighted_v.conv (exactCut u m x.val.val) -
        (C (Q x.val)).val)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun m => contract u m _)
        (tendsto_iff_norm_sub_tendsto_zero.mp hc)
    simpa only [map_sub, sub_add_cancel, zero_add] using! hz.add (h (C (Q x.val)))
  have he : back S (B x.val).val = target S x := by
    change S.orthogonalProjectionOnto (fixed.orthogonalProjectionOnto (B x.val).val) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl
  rw [← he]
  exact ((back S).continuous.tendsto _).comp hs

#check finite
#print axioms finite
#check apply_limit
#print axioms apply_limit
#check strong_apply
#print axioms strong_apply
#check cut_limit
#print axioms cut_limit
#check contract
#print axioms contract
#check first
#print axioms first
#check second
#print axioms second
end HilbertPolya.Spectral.Translation.OperatorMatrixLimits
