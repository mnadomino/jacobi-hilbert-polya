import Spectral.OperatorApproximation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! An orthonormal coefficient bound controls approximation-number sums. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorMinMax

open OperatorApproximation
open Finset InnerProductSpace
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The finite coefficient bound, with independent orthonormal input and output families. -/
def OrthonormalBound (T : V →L[ℂ] V) (B : ℝ) : Prop :=
  ∀ (m : ℕ) (f g : Fin m → V), Orthonormal ℂ f → Orthonormal ℂ g →
    (∑ i, ‖inner ℂ (g i) (T (f i))‖) ≤ B

private def unit (z : V) : V := (↑‖z‖ : ℂ)⁻¹ • z

private theorem unit_norm {z : V} (hz : z ≠ 0) : ‖unit z‖ = 1 := by
  rw [unit,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg z),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem inner_unit_norm {z : V} (hz : z ≠ 0) : ‖inner ℂ (unit z) z‖ = ‖z‖ := by
  simp only [unit,inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,Complex.norm_conj,
    norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
  change ‖z‖⁻¹ * ‖(↑‖z‖ : ℂ)‖^2 = ‖z‖
  rw [Complex.norm_of_nonneg (norm_nonneg z),pow_two,← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]

/-- A vector in the orthogonal complement whose image tests the norm of
the residual after subtracting a rank-bounded projected map. -/
theorem residual_unit (T : V →L[ℂ] V) (W : Submodule ℂ V) [W.HasOrthogonalProjection]
    {r : ℕ} (hr : Module.rank ℂ W ≤ (r : Cardinal)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < singular T r) :
    ∃ u : V, u ∈ Wᗮ ∧ ‖u‖ = 1 ∧ c < ‖T u‖ := by
  let A := T ∘L W.starProjection
  let D := T - A
  have hA : rank A ≤ (r : Cardinal) := by
    change (T.toLinearMap.comp W.starProjection.toLinearMap).rank ≤ _
    apply (LinearMap.rank_comp_le_right _ _).trans
    change Module.rank ℂ W.starProjection.range ≤ _
    rw [W.range_starProjection]
    exact hr
  have hD : c < ‖D‖ := hc.trans_le (singular_le_error T A hA)
  have hz : ∃ z : V, c * ‖z‖ < ‖D z‖ := by
    by_contra! h
    exact hD.not_ge (D.opNorm_le_bound hc0 h)
  obtain ⟨z,hz⟩ := hz
  let q := z - W.starProjection z
  have hq₁ : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal z
  have hq₂ : ‖q‖ ≤ ‖z‖ := by
    change ‖z - W.starProjection z‖ ≤ ‖z‖
    rw [← W.starProjection_orthogonal_val]
    exact Wᗮ.norm_starProjection_apply_le z
  have he : D z = T q := by
    change T z - T (W.starProjection z) = T (z - W.starProjection z)
    rw [map_sub]
  have hq : c * ‖q‖ < ‖T q‖ := by
    rw [he] at hz
    exact (mul_le_mul_of_nonneg_left hq₂ hc0).trans_lt hz
  have hq0 : q ≠ 0 := by
    intro e
    simp [e] at hq
  refine ⟨unit q,(Wᗮ).smul_mem _ hq₁,unit_norm hq0,?_⟩
  rw [unit,map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg q),inv_mul_eq_div]
  exact (lt_div_iff₀ (norm_pos_iff.mpr hq0)).mpr hq

variable [CompleteSpace V]

private theorem extend_pair (T : V →L[ℂ] V) {n : ℕ} (x y : Fin n → V)
    {ε : ℝ} (hε : 0 < ε) (hpos : 0 < singular T (2*n)) :
    ∃ u w : V, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
      (∀ j, inner ℂ u (x j) = 0) ∧ (∀ j, inner ℂ w (y j) = 0) ∧
      singular T (2*n) ≤ ‖inner ℂ w (T u)‖ + ε := by
  classical
  let d := univ.image x ∪ univ.image (fun j => T.adjoint (y j))
  let W := Submodule.span ℂ (d : Set V)
  have hcard : d.card ≤ 2*n := by
    refine (card_union_le _ _).trans ?_
    simpa [two_mul] using
      add_le_add (card_image_le (s := univ) (f := x))
        (card_image_le (s := univ) (f := fun j => T.adjoint (y j)))
  let _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ d.finite_toSet
  let _ : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hW : Module.rank ℂ W ≤ (↑(2*n) : Cardinal) := by
    exact (rank_span_finset_le d).trans (by exact_mod_cast hcard)
  let c := max 0 (singular T (2*n)-ε)
  have hc : c < singular T (2*n) := max_lt hpos (sub_lt_self _ hε)
  obtain ⟨u,huW,hu,huT⟩ := residual_unit T W hW (le_max_left _ _) hc
  have hTu : T u ≠ 0 :=
    norm_pos_iff.mp ((show 0 ≤ c from le_max_left _ _).trans_lt huT)
  refine ⟨u,unit (T u),hu,unit_norm hTu,?_,?_,?_⟩
  · intro j
    have hj : x j ∈ W := Submodule.subset_span
      (Finset.mem_union_left _ (Finset.mem_image_of_mem x (mem_univ j)))
    exact (W.mem_orthogonal' u).mp huW _ hj
  · intro j
    have hj : T.adjoint (y j) ∈ W := Submodule.subset_span
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => T.adjoint (y i)) (mem_univ j)))
    have e := (W.mem_orthogonal u).mp huW _ hj
    rw [ContinuousLinearMap.adjoint_inner_left] at e
    rw [unit,inner_smul_left,inner_eq_zero_symm.mp e,mul_zero]
  · rw [inner_unit_norm hTu]
    have hle : singular T (2*n)-ε ≤ c := le_max_right _ _
    linarith only [hle,huT]

private theorem finite_test (T : V →L[ℂ] V) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ i < n, 0 < singular T (2*i)) :
    ∃ f g : Fin n → V, Orthonormal ℂ f ∧ Orthonormal ℂ g ∧
      (∑ i ∈ range n, singular T (2*i)) ≤
        (∑ i, ‖inner ℂ (g i) (T (f i))‖) + (n:ℝ)*ε := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨f,g,hf,hg,hb⟩ := ih (fun i hi => hpos i (hi.trans (Nat.lt_succ_self n)))
    obtain ⟨u,w,hu,hw,huf,hwg,huw⟩ := extend_pair T f g hε (hpos n (Nat.lt_succ_self n))
    refine ⟨Matrix.vecCons u f,Matrix.vecCons w g,
      orthonormal_vecCons_iff.mpr ⟨hu,huf,hf⟩,
      orthonormal_vecCons_iff.mpr ⟨hw,hwg,hg⟩,?_⟩
    rw [sum_range_succ,Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Nat.cast_succ]
    linarith only [hb,huw]

theorem even_partial_sum_le (T : V →L[ℂ] V) {B : ℝ} (hB : 0 ≤ B)
    (hb : OrthonormalBound T B) (n : ℕ) : (∑ i ∈ range n, singular T (2*i)) ≤ B := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    by_cases hn : singular T (2*n) = 0
    · simpa only [sum_range_succ,hn,add_zero] using ih
    · have hp : 0 < singular T (2*n) :=
        lt_of_le_of_ne (singular_nonneg T _) (Ne.symm hn)
      have hpos (i : ℕ) (hi : i < n+1) : 0 < singular T (2*i) :=
        hp.trans_le (singular_antitone T (by omega))
      by_contra! h
      let s := ∑ i ∈ range (n+1), singular T (2*i)
      let ε := (s-B)/(2*((n:ℝ)+1))
      have hε : 0 < ε := div_pos (by exact sub_pos.mpr h) (by positivity)
      have he : ((n:ℝ)+1)*ε = (s-B)/2 := by
        dsimp [ε]
        field_simp
      obtain ⟨f,g,hf,hg,hfg⟩ := finite_test T (n+1) hε hpos
      have hbound := hb (n+1) f g hf hg
      change B < s at h
      change s ≤ _ at hfg
      rw [Nat.cast_succ,he] at hfg
      linarith only [h,hfg,hbound]

theorem partial_sum_le (T : V →L[ℂ] V) {B : ℝ} (hB : 0 ≤ B)
    (hb : OrthonormalBound T B) (m : ℕ) : (∑ i ∈ range m, singular T i) ≤ 2*B := by
  have hp (n : ℕ) : (∑ i ∈ range (2*n), singular T i) ≤
      2*(∑ i ∈ range n, singular T (2*i)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = (2*n+1)+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ]
      have h := singular_antitone T (Nat.le_succ (2*n))
      linarith only [ih,h]
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_).trans
    ((hp m).trans ?_)
  · exact fun i _ _ => singular_nonneg T i
  · exact mul_le_mul_of_nonneg_left (even_partial_sum_le T hB hb m) (by norm_num)

theorem summable_singular (T : V →L[ℂ] V) {B : ℝ} (hB : 0 ≤ B)
    (hb : OrthonormalBound T B) : Summable (singular T) :=
  summable_of_sum_range_le (singular_nonneg T) (partial_sum_le T hB hb)

theorem traceSum_le (T : V →L[ℂ] V) {B : ℝ} (hB : 0 ≤ B)
    (hb : OrthonormalBound T B) : traceSum T ≤ 2*B :=
  Real.tsum_le_of_sum_range_le (singular_nonneg T) (partial_sum_le T hB hb)

omit [CompleteSpace V] in
/-- Summability of approximation numbers gives finite-rank approximation
in their sum, by controlling a finite head with the operator-norm error
and shifting the remaining tail by the approximant rank. -/
theorem finite_rank_trace_approx (T : V →L[ℂ] V) (hT : Summable (singular T))
    {ε : ℝ} (hε : 0 < ε) : ∃ (r : ℕ) (H : V →L[ℂ] V),
      rank H ≤ (r : Cardinal) ∧ Summable (singular (T-H)) ∧ traceSum (T-H) < ε := by
  obtain ⟨m,hm⟩ := constant_uniform_tail T hT (ε/16) (by positivity)
  let l := m+1
  have hl : 0 < (l:ℝ) := by exact_mod_cast Nat.succ_pos m
  have ht (p q : ℕ) (hp : m ≤ p) :
      (∑ i ∈ Ico p q, singular T i) ≤ ε/16 := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => singular_nonneg T i)).trans (hm () q)
    exact fun i hi => mem_Ico.mpr ⟨hp.trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩
  have hblock : (l:ℝ) * singular T (2*l) ≤ ε/16 := by
    calc
      _ = ∑ _i ∈ Ico l (2*l), singular T (2*l) := by
        rw [sum_const,Nat.card_Ico,show 2*l-l=l by omega,nsmul_eq_mul]
      _ ≤ ∑ i ∈ Ico l (2*l), singular T i := sum_le_sum fun i hi =>
        singular_antitone T (le_of_lt (mem_Ico.mp hi).2)
      _ ≤ ε/16 := ht l (2*l) (Nat.le_succ m)
  let δ := ε/(16*(l:ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδl : (l:ℝ)*δ = ε/16 := by dsimp [δ]; field_simp
  obtain ⟨H,hH,hnorm⟩ := exists_approx T (2*l) hδ
  have hneg : rank (-H) ≤ (↑(2*l) : Cardinal) := by
    change Module.rank ℂ (-H.toLinearMap).range ≤ _
    rw [LinearMap.range_neg H.toLinearMap]
    exact hH
  have hshift (j : ℕ) : singular (T-H) (j+2*l) ≤ singular T j := by
    simpa only [sub_neg_eq_add,sub_add_cancel] using rank_shift (T-H) (-H) hneg j
  have hhead : (∑ i ∈ range (4*l), singular (T-H) i) ≤ ε/2 := by
    calc
      _ ≤ ∑ _i ∈ range (4*l), ‖T-H‖ := sum_le_sum fun i _ => singular_le_norm (T-H) i
      _ = 4*((l:ℝ)*‖T-H‖) := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]; norm_num; ring
      _ ≤ 4*((l:ℝ)*singular T (2*l) + (l:ℝ)*δ) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm.le hl.le) (by norm_num)
      _ ≤ ε/2 := by rw [hδl]; linarith only [hblock]
  have htail (L : ℕ) : (∑ i ∈ Ico (4*l) L, singular (T-H) i) ≤ ε/16 := by
    rw [sum_Ico_eq_sum_range]
    calc
      _ ≤ ∑ j ∈ range (L-4*l), singular T (2*l+j) := by
        apply sum_le_sum
        intro j _
        convert hshift (2*l+j) using 2
        omega
      _ = ∑ i ∈ Ico (2*l) (2*l+(L-4*l)), singular T i := by
        rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
      _ ≤ ε/16 := ht _ _ (by omega)
  have hall (L : ℕ) : (∑ i ∈ range L, singular (T-H) i) ≤ ε*3/4 := by
    by_cases hL : 4*l ≤ L
    · rw [← sum_range_add_sum_Ico _ hL]
      linarith only [hhead,htail L,hε]
    · have hle := sum_le_sum_of_subset_of_nonneg (f := singular (T-H))
        (range_mono (show L ≤ 4*l by omega)) (fun i _ _ => singular_nonneg (T-H) i)
      linarith only [hle,hhead,hε]
  exact ⟨2*l,H,hH,summable_of_sum_range_le (singular_nonneg _) hall,
    (Real.tsum_le_of_sum_range_le (singular_nonneg _) hall).trans_lt (by linarith)⟩

#check residual_unit
#check even_partial_sum_le
#check partial_sum_le
#check summable_singular
#check traceSum_le
#check finite_rank_trace_approx
#print axioms residual_unit
#print axioms even_partial_sum_le
#print axioms partial_sum_le
#print axioms summable_singular
#print axioms traceSum_le
#print axioms finite_rank_trace_approx

end HilbertPolya.Spectral.Translation.OperatorMinMax
