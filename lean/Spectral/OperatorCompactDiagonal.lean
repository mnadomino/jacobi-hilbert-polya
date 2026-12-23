import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped ENNReal
open Filter
noncomputable section
namespace OperatorCompactDiagonal
variable {ι : Type*} (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)]
local instance : DecidableEq ι := Classical.decEq ι

/-- The bounded diagonal action on the Hilbert sum. -/
def multiplier (c : ι → ℂ) (K : ℝ) (hK : 0 ≤ K) (hc : ∀ i, ‖c i‖ ≤ K) :
    lp E 2 →L[ℂ] lp E 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun i => c i • x i, (lp.memℓp x).norm.const_mul K |>.mono
        (fun i => by simpa [abs_of_nonneg hK, norm_smul] using
          mul_le_mul_of_nonneg_right (hc i) (norm_nonneg (x i))) |>.of_norm⟩
      map_add' x y := by
        ext i
        change c i • (x i + y i) = c i • x i + c i • y i
        exact smul_add _ _ _
      map_smul' a x := by ext i; simp [smul_smul, mul_comm] }
    K (fun x => by
      rw [← lp.norm_toNorm]
      conv_rhs => rw [← lp.norm_toNorm, ← abs_of_nonneg hK, ← Real.norm_eq_abs, ← norm_smul]
      apply lp.norm_mono (by norm_num) (fun i => ?_)
      simpa [abs_of_nonneg hK, norm_smul] using
        mul_le_mul_of_nonneg_right (hc i) (norm_nonneg (x i)))

@[simp] theorem multiplier_apply (c : ι → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ i, ‖c i‖ ≤ K) (x : lp E 2) (i : ι) :
    multiplier E c K hK hc x i = c i • x i := by
  simp [multiplier]

theorem multiplier_norm (c : ι → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ i, ‖c i‖ ≤ K) : ‖multiplier E c K hK hc‖ ≤ K := by
  exact LinearMap.mkContinuous_norm_le _ hK _

def trunc (c : ι → ℂ) (s : Finset ι) : lp E 2 →L[ℂ] lp E 2 :=
  ∑ i ∈ s, (c i • lp.singleContinuousLinearMap ℂ E 2 i).comp (lp.evalCLM ℂ E 2 i)

@[simp] theorem trunc_apply (c : ι → ℂ) (s : Finset ι) (x : lp E 2) (i : ι) :
    trunc E c s x i = if i ∈ s then c i • x i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trunc]
  | @insert j s hj ih =>
    have ht : trunc E c (insert j s) =
        (c j • lp.singleContinuousLinearMap ℂ E 2 j).comp (lp.evalCLM ℂ E 2 j) +
          trunc E c s := by simp [trunc, hj]
    rw [ht]
    change c j • lp.single 2 j (x j) i + trunc E c s x i = _
    by_cases h : i = j
    · subst i
      simp [hj, ih]
    · simp [h, ih]

theorem tail_bound (c : ι → ℂ) (K : ℝ) (hK : 0 ≤ K) (hc : ∀ i, ‖c i‖ ≤ K)
    (s : Finset ι) (ε : ℝ) (hε : 0 ≤ ε) (hs : ∀ i ∉ s, ‖c i‖ ≤ ε) :
    ‖multiplier E c K hK hc - trunc E c s‖ ≤ ε := by
  classical
  let d : ι → ℂ := fun i => if i ∈ s then 0 else c i
  have hd : ∀ i, ‖d i‖ ≤ ε := by
    intro i
    by_cases hi : i ∈ s
    · simp [d, hi, hε]
    · simpa [d, hi] using hs i hi
  have heq : multiplier E c K hK hc - trunc E c s = multiplier E d ε hε hd := by
    ext x i
    by_cases hi : i ∈ s <;> simp [hi, d]
  rw [heq]
  exact multiplier_norm E d ε hε hd

theorem trunc_compact [∀ i, FiniteDimensional ℂ (E i)] (c : ι → ℂ) (s : Finset ι) :
    IsCompactOperator (trunc E c s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [trunc] using (isCompactOperator_zero : IsCompactOperator (0 : lp E 2 →L[ℂ] lp E 2))
  | @insert i s hi ih =>
    have h : IsCompactOperator ((c i • lp.singleContinuousLinearMap ℂ E 2 i).comp
        (lp.evalCLM ℂ E 2 i)) := by
      let : LocallyCompactSpace (E i) := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ (E i)
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (c i • lp.singleContinuousLinearMap ℂ E 2 i)).comp_clm (lp.evalCLM ℂ E 2 i)
    simpa [trunc, hi] using h.add ih

theorem multiplier_compact [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (c : ι → ℂ) (K : ℝ) (hK : 0 ≤ K) (hc : ∀ i, ‖c i‖ ≤ K)
    (hfinite : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖c i‖}.Finite) :
    IsCompactOperator (multiplier E c K hK hc) := by
  classical
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let s : Finset ι := (hfinite (ε / 2) (by positivity)).toFinset
  refine ⟨trunc E c s, trunc_compact E c s, ?_⟩
  rw [dist_eq_norm]
  have hs : ∀ i ∉ s, ‖c i‖ ≤ ε / 2 := by
    intro i hi
    have : ¬ ε / 2 ≤ ‖c i‖ := by simpa [s] using hi
    exact le_of_lt (lt_of_not_ge this)
  exact lt_of_le_of_lt (tail_bound E c K hK hc s (ε / 2) (by positivity) hs) (by linarith)

#print axioms multiplier_apply
#print axioms multiplier_norm
#print axioms trunc_apply
#print axioms tail_bound
#print axioms trunc_compact
#print axioms multiplier_compact
end OperatorCompactDiagonal
