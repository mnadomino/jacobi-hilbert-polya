import Spectral.OperatorConjugate
import Spectral.OperatorInvert
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! Totality and nonzero spectrum of the even quotient inverse square. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorEven

open OperatorInvert OperatorConjugate OperatorRoots OperatorAdjoint
open Arithmetic InnerProductSpace
open scoped ComplexConjugate ENNReal

abbrev EvenSpace : Type := ↥(evenPart Theta.reflect_K)

/-- The inverse square as a bounded Hilbert-space operator on the even space. -/
def evenOperator : EvenSpace →L[ℂ] EvenSpace := evenInverseSquare

local notation "A" => evenOperator

def evenAdjoint : EvenSpace →L[ℂ] EvenSpace :=
  ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EvenSpace) (F := EvenSpace) A

theorem even_primal_root_total :
    (Submodule.span ℂ {x : Even | ∃ s ∈ XiZeros,
      inverseValue s ≠ 0 ∧ ∃ n : ℕ, (evenOffset (inverseValue s) ^ n) x = 0}
      ).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← even_primal_total]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro x ⟨s,hs,hx⟩
  have hs0 : s ≠ 0 := fun e => zero_off (e ▸ hs)
  exact Submodule.subset_span ⟨s,hs,mul_ne_zero (inv_ne_zero hs0) (inv_ne_zero hs0),
    (even_generalized_iff hs x).mpr ⟨hx,x.property⟩⟩

theorem adjoint_inverseG_J (x : Space) :
    inverseG.adjoint (J x) = J (inverseG x) := by
  apply ext_inner_right ℂ
  intro y
  let u : domain Theta.K := ⟨inverseG x,inverseG_mem_domain x⟩
  let v : domain Theta.K := ⟨inverseG y,inverseG_mem_domain y⟩
  have h := LinearPMap.adjoint_isFormalAdjoint (generator_dense Theta.K)
    ⟨J u.val,J_mem_adjoint u⟩ v
  rw [adjoint_J] at h
  change inner ℂ (J (G Theta.K u)) v.val = inner ℂ (J u.val) (G Theta.K v) at h
  have hu : G Theta.K u = x := G_inverseG x
  have hv : G Theta.K v = y := G_inverseG y
  rw [hu,hv] at h
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact h

theorem adjoint_inverseSquare_J (x : Space) :
    inverseSquare.adjoint (J x) = J (inverseSquare x) := by
  have e : inverseSquare = inverseG ∘L inverseG := by
    ext y
    exact inverseSquare_eq y
  rw [e,ContinuousLinearMap.adjoint_comp]
  change inverseG.adjoint (inverseG.adjoint (J x)) = J (inverseG (inverseG x))
  rw [adjoint_inverseG_J,adjoint_inverseG_J]

theorem adjoint_evenProjection (x : Space) :
    evenAdjoint (evenProjection x) = evenProjection (inverseSquare.adjoint x) := by
  apply ext_inner_right ℂ
  intro y
  rw [evenAdjoint,ContinuousLinearMap.adjoint_inner_left,evenProjection_inner,evenProjection_inner,
    ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (inner ℂ x) (evenInverseSquare_val y)

def adjointOffset (μ : ℂ) : Module.End ℂ Even :=
  evenAdjoint.toLinearMap - μ • LinearMap.id

private theorem adjointOffset_project_J (μ : ℂ) (x : Space) :
    adjointOffset (conj μ) (evenProjection (J x)) = evenProjection (J (sqOffset μ x)) := by
  change evenAdjoint (evenProjection (J x)) - conj μ • evenProjection (J x) =
    evenProjection (J (inverseSquare x - μ • x))
  rw [adjoint_evenProjection,adjoint_inverseSquare_J,map_sub,map_smulₛₗ,map_sub,map_smul]

theorem adjointOffset_pow_project_J (μ : ℂ) (n : ℕ) (x : Space) :
    (adjointOffset (conj μ) ^ n) (evenProjection (J x)) =
      evenProjection (J ((sqOffset μ ^ n) x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply,ih,adjointOffset_project_J]

theorem even_adjoint_root_total :
    (Submodule.span ℂ {x : Even | ∃ s ∈ XiZeros,
      conj (inverseValue s) ≠ 0 ∧ ∃ n : ℕ,
        (adjointOffset (conj (inverseValue s)) ^ n) x = 0}
      ).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← even_adjoint_total]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,j,hj,rfl⟩
  have hs0 : s ≠ 0 := fun e => zero_off (e ▸ hs)
  have h : J (k hs hj) ∈ squareRootSpace (inverseValue s) := by
    rw [squareRootSpace_pair hs]
    exact Submodule.mem_sup_left (primal_rootSpace hs hj)
  obtain ⟨n,hn⟩ := (mem_squareRootSpace _ _).mp h
  apply Submodule.subset_span
  have hne : conj (inverseValue s) ≠ 0 := by
    intro e
    exact mul_ne_zero (inv_ne_zero hs0) (inv_ne_zero hs0)
      ((starRingEnd ℂ).injective (e.trans (map_zero _).symm))
  refine ⟨s,hs,hne,n,?_⟩
  have e := adjointOffset_pow_project_J (inverseValue s) n (J (k hs hj))
  rw [J_involutive,hn,map_zero,map_zero] at e
  exact e

theorem even_compact : IsCompactOperator A := by
  have h : IsCompactOperator inverseG :=
    Blaschke.compact_of_square_summable _ _ hilbertSchmidt_inverseG
  have e : A = evenProjection ∘L inverseG ∘L inverseG ∘L Even.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    change A x = evenProjection (inverseG (inverseG x.val))
    rw [← inverseSquare_eq,← evenInverseSquare_val,evenProjection_fix,evenOperator]
  rw [e]
  exact (h.comp_clm (inverseG ∘L Even.subtypeL)).clm_comp evenProjection

theorem even_nonzero_spectrum {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ A ↔ ∃ s ∈ XiZeros, inverseValue s = μ := by
  rw [← IsCompactOperator.hasEigenvalue_iff_mem_spectrum (𝕜 := ℂ) (X := Even)
    (T := A) even_compact hμ]
  constructor
  · intro h
    by_contra! ho
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    refine hx.2 (even_generalized_off ho x 1 ?_)
    simpa [evenOffset,sub_eq_zero,evenOperator] using hx.apply_eq_smul
  · rintro ⟨s,hs,rfl⟩
    let m := XiOrder s
    have hm : 0 < m := (XiOrder_pos_iff s).mpr hs
    have hsmall : ¬ ∀ x : Even, x.val ∈ pairedEven s →
        (evenOffset (inverseValue s) ^ (m-1)) x = 0 :=
      fun h => (by omega : ¬ m ≤ m-1) ((even_chain_length hs _).mp h)
    push Not at hsmall
    obtain ⟨x,hx,hne⟩ := hsmall
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (x := (evenOffset (inverseValue s) ^ (m-1)) x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hne⟩
    have hzero := (even_chain_length hs m).mpr le_rfl x hx
    rw [show m = (m-1)+1 by omega,pow_succ',Module.End.mul_apply] at hzero
    exact sub_eq_zero.mp hzero

theorem projection_inverseSquare (x : Space) :
    evenProjection (inverseSquare x) = A (evenProjection x) := by
  apply Subtype.ext
  change (evenProjection (inverseSquare x)).val = inverseSquare (evenProjection x).val
  rw [evenProjection_val,evenProjection_val,map_smul,map_add]
  exact congrArg (fun y : Space => (2 : ℂ)⁻¹ • (inverseSquare x + y))
    (correctionInverse.inverseSquare_reflect x).symm

private theorem inner_projection_right (y : EvenSpace) (x : Space) :
    inner ℂ y (evenProjection x) = inner ℂ y.val x := by
  rw [← inner_conj_symm,evenProjection_inner,inner_conj_symm]

theorem evenAdjoint_val (x : EvenSpace) : (evenAdjoint x).val = inverseSquare.adjoint x.val := by
  apply ext_inner_right ℂ
  intro y
  calc
    _ = inner ℂ (evenAdjoint x) (evenProjection y) := (inner_projection_right _ _).symm
    _ = inner ℂ x (A (evenProjection y)) := by
      rw [evenAdjoint,ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ x.val (inverseSquare y) := by
      rw [← projection_inverseSquare,inner_projection_right]
    _ = _ := (inverseSquare.adjoint_inner_left _ _).symm

private theorem adjointOffset_pow_J (μ : ℂ) (n : ℕ) (x : EvenSpace) :
    J (((adjointOffset (conj μ) ^ n) x).val) = (sqOffset μ ^ n) (J x.val) := by
  have h (y : EvenSpace) : J ((adjointOffset (conj μ) y).val) = sqOffset μ (J y.val) := by
    change J ((evenAdjoint y).val - conj μ • y.val) = inverseSquare (J y.val) - μ • J y.val
    have he := adjoint_inverseSquare_J (J y.val)
    rw [J_involutive] at he
    rw [evenAdjoint_val,he,map_sub,map_smulₛₗ,J_involutive,starRingEnd_self_apply]
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ',Module.End.mul_apply,h,ih]

theorem even_adjoint_generalized_iff {s : ℂ} (hs : s ∈ XiZeros) (x : EvenSpace) :
    (∃ n : ℕ, (adjointOffset (conj (inverseValue s)) ^ n) x = 0) ↔
      J x.val ∈ rootSpace s ⊔ rootSpace (-s) := by
  rw [← squareRootSpace_pair hs,mem_squareRootSpace]
  refine exists_congr fun n => ⟨fun h => ?_,fun h => ?_⟩
  · rw [← adjointOffset_pow_J,h]
    exact map_zero J
  · apply Subtype.ext
    apply (show Function.Involutive J from J_involutive).injective
    rw [adjointOffset_pow_J,h]
    exact (map_zero J).symm

private def quotientBasis : HilbertBasis ℕ ℂ Space :=
  Blaschke.quotientBasis Enumerate.nodes Enumerate.nodes_spec

private theorem parseval (x : Space) :
    HasSum (fun i => ‖inner ℂ (quotientBasis i) x‖^2) (‖x‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,
    HilbertBasis.repr_apply_apply,LinearIsometryEquiv.norm_map] using
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (quotientBasis.repr x))

theorem hilbertSchmidt_adjoint_inverseG :
    Summable (fun i => ‖inverseG.adjoint (quotientBasis i)‖^2) := by
  apply summable_of_sum_le (c := ∑' j, ‖inverseG (quotientBasis j)‖^2)
    (fun _ => sq_nonneg _)
  intro S
  have hj (i : ℕ) : HasSum
      (fun j => ‖inner ℂ (quotientBasis i) (inverseG (quotientBasis j))‖^2)
      (‖inverseG.adjoint (quotientBasis i)‖^2) := by
    convert parseval (inverseG.adjoint (quotientBasis i)) using 1
    ext j
    rw [norm_inner_symm (quotientBasis j),ContinuousLinearMap.adjoint_inner_left]
  have hsum (T : Finset ℕ) : Summable
      (fun j => ∑ i ∈ T, ‖inner ℂ (quotientBasis i) (inverseG (quotientBasis j))‖^2) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      simpa only [Finset.sum_insert hi] using (hj i).summable.add ih
  calc
    _ = ∑ i ∈ S, ∑' j, ‖inner ℂ (quotientBasis i) (inverseG (quotientBasis j))‖^2 :=
      Finset.sum_congr rfl (fun i _ => (hj i).tsum_eq.symm)
    _ = ∑' j, ∑ i ∈ S, ‖inner ℂ (quotientBasis i) (inverseG (quotientBasis j))‖^2 :=
      (Summable.tsum_finsetSum (fun i _ => (hj i).summable)).symm
    _ ≤ _ := Summable.tsum_le_tsum (fun j =>
      quotientBasis.orthonormal.sum_inner_products_le (inverseG (quotientBasis j)))
      (hsum S) hilbertSchmidt_inverseG

/-- The rank-one terms of the even compression of the square. -/
def evenRankTerm (i : ℕ) : EvenSpace →L[ℂ] EvenSpace :=
  rankOne ℂ (evenProjection (inverseG (quotientBasis i)))
    (evenProjection (inverseG.adjoint (quotientBasis i)))

theorem evenRankTerm_summable_norm : Summable (fun i => ‖evenRankTerm i‖) := by
  refine ((hilbertSchmidt_inverseG.add hilbertSchmidt_adjoint_inverseG).mul_left
    (‖evenProjection‖^2 / 2)).of_nonneg_of_le
    (fun i => ContinuousLinearMap.opNorm_nonneg (evenRankTerm i)) fun i => ?_
  simp only [evenRankTerm,norm_rankOne]
  calc
    _ ≤ (‖evenProjection‖ * ‖inverseG (quotientBasis i)‖) *
        (‖evenProjection‖ * ‖inverseG.adjoint (quotientBasis i)‖) :=
      mul_le_mul (evenProjection.le_opNorm _) (evenProjection.le_opNorm _)
        (norm_nonneg _) (mul_nonneg (evenProjection.opNorm_nonneg) (norm_nonneg _))
    _ ≤ _ := by
      change _ ≤ (‖evenProjection‖^2 / 2) *
        (‖inverseG (quotientBasis i)‖^2 + ‖inverseG.adjoint (quotientBasis i)‖^2)
      have h := sq_nonneg (‖inverseG (quotientBasis i)‖ - ‖inverseG.adjoint (quotientBasis i)‖)
      calc
        _ = (‖evenProjection‖^2 / 2) *
            (2 * ‖inverseG (quotientBasis i)‖ * ‖inverseG.adjoint (quotientBasis i)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg (sq_nonneg _) (by norm_num))

set_option maxHeartbeats 500000 in
/-- Trace-class factorization as an operator-norm absolutely summable
series of rank-one operators on the actual even space. -/
theorem evenRankTerm_hasSum : HasSum evenRankTerm evenOperator := by
  have hs : Summable evenRankTerm := Summable.of_norm (f := evenRankTerm)
    evenRankTerm_summable_norm
  have h : HasSum evenRankTerm (∑' i, evenRankTerm i) := hs.hasSum
  suffices eq : (∑' i, evenRankTerm i) = evenOperator from eq ▸ h
  apply ContinuousLinearMap.ext
  intro x
  have hx : HasSum (fun i => evenRankTerm i x) ((∑' i, evenRankTerm i) x) :=
    h.mapL (ContinuousLinearMap.apply ℂ EvenSpace x)
  have he := (quotientBasis.hasSum_repr (inverseG x.val)).mapL (evenProjection ∘L inverseG)
  have ht : HasSum (fun i => evenRankTerm i x) (evenInverseSquare x) := by
    rw [show evenInverseSquare x = evenProjection (inverseG (inverseG x.val)) by
      rw [← inverseSquare_eq,← evenInverseSquare_val,evenProjection_fix]]
    convert he using 1
    · ext i
      simp only [evenRankTerm,rankOne_apply,evenProjection_inner,
        ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply,map_smul,
        HilbertBasis.repr_apply_apply]
    · rfl
  exact hx.unique ht

#check hilbertSchmidt_adjoint_inverseG
#check evenRankTerm_summable_norm
#check evenRankTerm_hasSum
#check evenAdjoint_val
#check even_adjoint_generalized_iff
#print axioms hilbertSchmidt_adjoint_inverseG
#print axioms evenRankTerm_summable_norm
#print axioms evenRankTerm_hasSum
#print axioms evenAdjoint_val
#print axioms even_adjoint_generalized_iff

#check even_primal_root_total
#check adjoint_inverseG_J
#check adjoint_inverseSquare_J
#check adjoint_evenProjection
#check adjointOffset_pow_project_J
#check even_adjoint_root_total
#check even_compact
#check even_nonzero_spectrum
#print axioms even_primal_root_total
#print axioms adjoint_inverseG_J
#print axioms adjoint_inverseSquare_J
#print axioms adjoint_evenProjection
#print axioms adjointOffset_pow_project_J
#print axioms even_adjoint_root_total
#print axioms even_compact
#print axioms even_nonzero_spectrum

end HilbertPolya.Spectral.Translation.OperatorEven
