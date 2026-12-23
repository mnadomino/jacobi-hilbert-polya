import Spectral.OperatorMatrixLimits
import Spectral.OperatorPowerRoot
import Spectral.OperatorSections

/-! Fixed-power trace limits on the ambient even space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology

namespace HilbertPolya.Spectral.Translation.OperatorPowerLimits
open OperatorApproximation OperatorSection OperatorMatrixLimits PowerRoot

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Submodule ℂ H) [FiniteDimensional ℂ U]

omit [CompleteSpace H] in
theorem support (T A : U →L[ℂ] U) :
    HasSum (singular (extend U T - extend U A))
      (∑ i ∈ Finset.range (Module.finrank ℂ U), singular (extend U T - extend U A) i) := by
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  apply singular_eq_zero_of_rank
  have h : LinearMap.range (extend U T - extend U A).toLinearMap ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact U.sub_mem (T (U.orthogonalProjectionOnto x)).property
      (A (U.orthogonalProjectionOnto x)).property
  have hle : Module.finrank ℂ U ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  exact (Submodule.rank_mono h).trans ((Module.finrank_eq_rank ℂ U).symm.le.trans
    (by exact_mod_cast hle))

def TraceLimit {α : Type*} (Z : α → H →L[ℂ] H) (l : Filter α) (A : H →L[ℂ] H) :=
  (∀ i, Summable (singular (Z i - A))) ∧ Tendsto (fun i => traceSum (Z i - A)) l (𝓝 0)

theorem power_limit {α : Type*} {l : Filter α} {T : α → U →L[ℂ] U} {A : U →L[ℂ] U}
    (h : NormLimit T l A) {k : ℕ} (hk : 0 < k) :
    TraceLimit (fun i => Ck k (extend U (T i))) l (Ck k (extend U A)) := by
  simp_rw [Ck_extend U hk]
  refine ⟨fun i => (support U _ _).summable, ?_⟩
  have hc : Continuous (extend U) := by
    unfold extend
    fun_prop
  have ht := (hc.tendsto _).comp (Ck_tendsto k h)
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp ht
  have hs (j : ℕ) :
      Tendsto (fun i => singular (extend U (Ck k (T i)) - extend U (Ck k A)) j) l (𝓝 0) :=
    squeeze_zero (fun i => singular_nonneg _ _) (fun i => singular_le_norm _ _) hn
  unfold traceSum
  simp_rw [(support U _ _).tsum_eq]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range (Module.finrank ℂ U))
    (fun j _ => hs j)

end

variable (S : Submodule ℂ E) [FiniteDimensional ℂ S]

def finiteOp (u : Shifts) (m : ℕ) (L : ℝ) : E →L[ℂ] E :=
  extend (H := E) S (matrix S u m L)

def interim (u : Shifts) (m : ℕ) : E →L[ℂ] E := extend (H := E) S (middle S u m)

def compressed : E →L[ℂ] E := S.starProjection ∘L B ∘L S.starProjection

theorem first_power {k : ℕ} (hk : 0 < k) {u : Shifts} (hu : Function.Injective u) (m : ℕ) :
    TraceLimit (H := E) (fun L => Ck (H := E) k (finiteOp S u m L)) atTop
      (Ck (H := E) k (interim S u m)) :=
  power_limit (H := E) S (first S hu m) hk

theorem second_power {k : ℕ} (hk : 0 < k) {u : Shifts} (hu : Function.Surjective u) :
    TraceLimit (H := E) (fun m => Ck (H := E) k (interim S u m)) atTop
      (Ck (H := E) k (compressed S)) :=
  power_limit (H := E) S (second S hu) hk

theorem matrix_formula (u : Shifts) (m : ℕ) (L : ℝ) :
    finiteOp S u m L =
      S.starProjection ∘L fixed.orthogonalProjectionOnto ∘L cutoff u m L ∘L
      (OperatorTruncation.vL_kernel L).conv ∘L cutoff u m L ∘L fixed.subtypeL ∘L
      S.starProjection := rfl

#check matrix_formula
#print axioms matrix_formula
#check support
#print axioms support
#check power_limit
#print axioms power_limit
#check first_power
#print axioms first_power
#check second_power
#print axioms second_power
end HilbertPolya.Spectral.Translation.OperatorPowerLimits
