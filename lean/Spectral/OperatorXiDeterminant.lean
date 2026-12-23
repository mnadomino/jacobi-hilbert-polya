import Spectral.OperatorArithmeticIdentification
import Spectral.OperatorOrders

/-! F03. Use the existing Xi occurrence labels to compare the spectral
products of the actual even operator and its positive limit. The analytic
normalization to Xi is a separate input until a factorization is available. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Module End
open scoped Topology BigOperators

namespace HilbertPolya.Spectral.Translation.OperatorXiDeterminant

open Arithmetic OperatorEven OperatorKernelInv OperatorInvert PowerRoot

local instance : CompleteSpace EvenSpace := (even_closed Theta.reflect_K).completeSpace_coe

abbrev Occurrence := PairLabel XiZeros XiOrder
abbrev Representative := {s : ℂ // s ∈ XiZeros ∧ 0 < s.re}

private theorem value_neg (s : ℂ) : inverseValue (-s) = inverseValue s := by
  simp [inverseValue]

private theorem value_eq {s t : ℂ} (h : inverseValue s = inverseValue t) :
    t = s ∨ t = -s := by
  have h' : (t⁻¹ - s⁻¹) * (t⁻¹ + s⁻¹) = 0 := by
    have he : t⁻¹ * t⁻¹ = s⁻¹ * s⁻¹ := h.symm
    linear_combination he
  rcases mul_eq_zero.mp h' with h₁ | h₂
  · exact Or.inl (inv_injective (sub_eq_zero.mp h₁))
  · exact Or.inr (inv_injective (by rw [inv_neg]; exact eq_neg_of_add_eq_zero_left h₂))

abbrev NonzeroSpectrum := {μ : ℂ // μ ∈ spectrum ℂ A ∧ μ ≠ 0}

def primalValues : Representative ≃ NonzeroSpectrum :=
  Equiv.ofBijective (fun s =>
    let hne : inverseValue s.val ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Xi_off s.val s.property.1 ∘ congrArg Complex.re))
        (inv_ne_zero (Xi_off s.val s.property.1 ∘ congrArg Complex.re))
    ⟨inverseValue s.val, (OperatorArithmetic.spectrum_iff hne).2 ⟨s.val, s.property.1, rfl⟩, hne⟩)
    (by
      constructor
      · intro s t h
        rcases value_eq (congrArg Subtype.val h) with he | he
        · exact Subtype.ext he.symm
        · have hs := s.property.2
          have ht := t.property.2
          rw [he, Complex.neg_re] at ht
          linarith
      · intro μ
        obtain ⟨s, hs, he⟩ := (OperatorArithmetic.spectrum_iff μ.property.2).1 μ.property.1
        rcases lt_or_gt_of_ne (Xi_off s hs) with hn | hp
        · exact ⟨⟨-s, (XiZeros_neg s hs).1, by simpa using neg_pos.mpr hn⟩,
            Subtype.ext ((value_neg s).trans he)⟩
        · exact ⟨⟨s, hs, hp⟩, Subtype.ext he⟩)

abbrev PrimalIndex := Σ μ : NonzeroSpectrum,
  Fin (finrank ℂ (genEigenspace A.toLinearMap μ.val ⊤))

/-- One algebraic eigenvalue occurrence for each order label of each pair. -/
def primalIndex : Occurrence ≃ PrimalIndex :=
  Equiv.sigmaCongr primalValues (fun s => finCongr (OperatorArithmeticMultiplicity.root_order s.property.1).symm)

@[simp] theorem primalIndex_value (i : Occurrence) :
    (primalIndex i).1.val = inverseValue (repPair i) := rfl

abbrev PositiveSpectrum (B : EvenSpace →L[ℂ] EvenSpace) :=
  {b : ℝ // 0 < b ∧ (b : ℂ) ∈ spectrum ℂ B}

abbrev LimitIndex (B : EvenSpace →L[ℂ] EvenSpace) :=
  Σ b : PositiveSpectrum B, Fin (finrank ℂ (eigenspace B.toLinearMap (b.val : ℂ)))

private theorem label_norm_pos (i : Occurrence) : 0 < ‖repPair i‖ :=
  norm_pos_iff.mpr fun h => Xi_off _ i.1.property.1 (by simpa [repPair] using congrArg Complex.re h)

private def limitValue {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B))
    (i : Occurrence) : PositiveSpectrum B :=
  have hb : 0 < (‖repPair i‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (label_norm_pos i))
  ⟨_, hb, (OperatorArithmeticRadiusLink.spectrum_iff hc hB hb).2 ⟨_, i.1.property.1, rfl⟩⟩

private def radiusFiber {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B))
    (b : PositiveSpectrum B) {r : ℝ} (he : b.val = (r ^ 2)⁻¹) (hr : 0 < r) :
    {i // limitValue hc hB i = b} ≃ RadiusLabels.Label r where
  toFun i :=
    have h := congrArg Subtype.val i.property
    have hn : ‖repPair i.val‖ = r := by
      change (‖repPair i.val‖ ^ 2)⁻¹ = b.val at h
      rw [he] at h
      nlinarith [inv_injective h, norm_nonneg (repPair i.val)]
    ⟨⟨repPair i.val, RadiusLabels.mem_reps.mpr ⟨i.val.1.property.1, i.val.1.property.2, hn⟩⟩, i.val.2⟩
  invFun i :=
    have hi := RadiusLabels.mem_reps.mp i.1.property
    ⟨⟨⟨i.1.val, hi.1, hi.2.1⟩, i.2⟩, Subtype.ext (by
      change (‖i.1.val‖ ^ 2)⁻¹ = b.val
      rw [hi.2.2, he])⟩
  left_inv := by rintro ⟨⟨⟨s, hs⟩, k⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨s, hs⟩, k⟩; rfl

private def limitFiber {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B))
    (b : PositiveSpectrum B) :
    {i // limitValue hc hB i = b} ≃ Fin (finrank ℂ (eigenspace B.toLinearMap (b.val : ℂ))) := by
  classical
  have h := (OperatorArithmeticRadiusLink.spectrum_iff hc hB b.property.1).1 b.property.2
  let s := Classical.choose h
  have hs := Classical.choose_spec h
  have hr : 0 < ‖s‖ := norm_pos_iff.mpr fun h => Xi_off s hs.1 (by simpa using congrArg Complex.re h)
  let e := radiusFiber hc hB b hs.2 hr
  obtain ⟨h1, h2, h3⟩ := RadiusLabels.transversal ‖s‖
  have hm := OperatorArithmeticMultiplicity.eigenspace_finrank hB hr _ h1 h2 h3
  refine e.trans (Fintype.equivFinOfCardEq ((RadiusLabels.card_label ‖s‖).trans ?_))
  rw [hs.2]
  exact hm.symm

/-- All equal-radius occurrences are retained in the limit eigenspaces. -/
def limitIndex {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B)) :
    Occurrence ≃ LimitIndex B :=
  (Equiv.sigmaFiberEquiv (limitValue hc hB)).symm.trans (Equiv.sigmaCongrRight (limitFiber hc hB))

@[simp] theorem limitIndex_value {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B)) (i : Occurrence) :
    (limitIndex hc hB i).1.val = modeWeight (repPair i) := rfl

theorem primal_hasProd_iff (z d : ℂ) :
    HasProd (fun i : PrimalIndex => 1 - z ^ 2 * i.1.val) d ↔
    HasProd (fun i : Occurrence => 1 - z ^ 2 * ((repPair i) ^ 2)⁻¹) d := by
  have hv (i : Occurrence) : inverseValue (repPair i) = ((repPair i) ^ 2)⁻¹ := by
    rw [inverseValue, ← pow_two, inv_pow]
  simpa only [Function.comp_def, primalIndex_value, hv] using
    (primalIndex.hasProd_iff (f := fun i : PrimalIndex => 1 - z ^ 2 * i.1.val) (a := d)).symm

theorem limit_hasProd_iff {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B)) (z d : ℂ) :
    HasProd (fun i : LimitIndex B => 1 - z ^ 2 * (i.1.val : ℂ)) d ↔
    HasProd (fun i : Occurrence => 1 - z ^ 2 * (modeWeight (repPair i) : ℂ)) d := by
  simpa only [Function.comp_def, limitIndex_value] using
    ((limitIndex hc hB).hasProd_iff (f := fun i : LimitIndex B => 1 - z ^ 2 * (i.1.val : ℂ)) (a := d)).symm

theorem operator_hasProd_iff {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B))
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) (z d : ℂ) :
    HasProd (fun i : LimitIndex B => 1 - z ^ 2 * (i.1.val : ℂ)) d ↔
    HasProd (fun i : PrimalIndex => 1 - z ^ 2 * i.1.val) d :=
  (limit_hasProd_iff hc hB z d).trans <|
    (pairedDeterminant_hasProd_iff (bands.occurrences Xi_data (fun i : Occurrence => i.1.property.1)) z d).trans
      (primal_hasProd_iff z d).symm

/-- The radial counting bound controls the full occurrence family, with repeats. -/
theorem summable_occurrence : Summable (fun i : Occurrence => modeWeight (repPair i)) := by
  refine (summable_sigma_of_nonneg (fun i : Occurrence => by
    dsimp [modeWeight]; positivity)).2 ⟨fun _ => Summable.of_finite, ?_⟩
  have hs := OperatorOrders.summable_inverse_square.comp_injective
    (i := fun s : Representative => (⟨s.val, s.property.1⟩ : XiZeros))
    (fun _ _ h => Subtype.ext (congrArg (fun s : XiZeros => s.val) h))
  simpa [Function.comp_def, repPair, modeWeight, div_eq_mul_inv] using hs

theorem primal_summable : Summable (fun i : PrimalIndex => ‖i.1.val‖) := by
  apply primalIndex.summable_iff.mp
  simpa [Function.comp_def, inverseValue, modeWeight, norm_mul, pow_two] using summable_occurrence

theorem limit_summable {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B)) :
    Summable (fun i : LimitIndex B => ‖(i.1.val : ℂ)‖) := by
  apply (limitIndex hc hB).summable_iff.mp
  have hnon (i : Occurrence) : 0 ≤ modeWeight (repPair i) := inv_nonneg.mpr (sq_nonneg _)
  exact summable_occurrence.congr (fun i => by
    simp only [Function.comp_apply, limitIndex_value, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnon i)])

/-- Absolute summability of the eigenvalues gives convergence of the unordered
product, including when one of the factors vanishes. -/
private theorem spectralProduct_multipliable {ι : Type*} {a : ι → ℂ}
    (ha : Summable (fun i => ‖a i‖)) (z : ℂ) :
    Multipliable (fun i => 1 - z ^ 2 * a i) := by
  classical
  let f (i : ι) := -(z ^ 2) * a i
  let u (i : ι) := ‖f i‖
  have hu : Summable u := by simpa only [u, f, norm_mul, norm_neg] using ha.mul_left ‖z ^ 2‖
  have hnon (i : ι) : 0 ≤ u i := norm_nonneg _
  have hprod : Summable (fun s : Finset ι => ∏ i ∈ s, u i) := by
    refine summable_of_sum_le (c := Real.exp (∑' i, u i))
      (fun s => Finset.prod_nonneg fun i _ => hnon i) fun T => ?_
    calc ∑ s ∈ T, ∏ i ∈ s, u i
        ≤ ∑ s ∈ (T.biUnion id).powerset, ∏ i ∈ s, u i :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun _ hs => Finset.mem_powerset.mpr
            (Finset.subset_biUnion_of_mem id hs)) (fun _ _ _ => Finset.prod_nonneg fun i _ => hnon i)
      _ = ∏ i ∈ T.biUnion id, (1 + u i) := (Finset.prod_one_add _).symm
      _ ≤ Real.exp (∑ i ∈ T.biUnion id, u i) := Real.prod_one_add_le_exp_sum _ hnon
      _ ≤ Real.exp (∑' i, u i) := Real.exp_le_exp.mpr (hu.sum_le_tsum _ fun i _ => hnon i)
  have hf : Summable (fun s : Finset ι => ∏ i ∈ s, f i) :=
    hprod.of_norm_bounded (fun s => Finset.norm_prod_le s f)
  simpa [f, sub_eq_add_neg] using multipliable_one_add_of_summable_prod hf

theorem primal_multipliable (z : ℂ) : Multipliable (fun i : PrimalIndex => 1 - z ^ 2 * i.1.val) :=
  spectralProduct_multipliable primal_summable z

theorem limit_multipliable {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B)) (z : ℂ) :
    Multipliable (fun i : LimitIndex B => 1 - z ^ 2 * (i.1.val : ℂ)) :=
  spectralProduct_multipliable (limit_summable hc hB) z

theorem operator_tprod_eq {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B))
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) (z : ℂ) :
    tprod (fun i : LimitIndex B => 1 - z ^ 2 * (i.1.val : ℂ)) =
      tprod (fun i : PrimalIndex => 1 - z ^ 2 * i.1.val) :=
  ((operator_hasProd_iff hc hB bands z _).2 (primal_multipliable z).hasProd).tprod_eq

/-- An analytic paired-product normalization evaluates both spectral products. -/
theorem normalized_hasProd {B : EvenSpace →L[ℂ] EvenSpace} (hc : IsCompactOperator B)
    (hB : Tendsto (fun n : ℕ => Ck (H := EvenSpace) (n + 1) A) atTop (𝓝 B))
    {p q : ℕ} (bands : TwoBands XiZeros XiOrder p q) (z : ℂ)
    (hXi : HasProd (fun i : Occurrence => 1 - z ^ 2 * ((repPair i) ^ 2)⁻¹) (Xi z / Xi 0)) :
    HasProd (fun i : PrimalIndex => 1 - z ^ 2 * i.1.val) (Xi z / Xi 0) ∧
    HasProd (fun i : LimitIndex B => 1 - z ^ 2 * (i.1.val : ℂ)) (Xi z / Xi 0) := by
  have hA := (primal_hasProd_iff z _).2 hXi
  exact ⟨hA, (operator_hasProd_iff hc hB bands z _).2 hA⟩

#print axioms primalIndex_value
#print axioms limitIndex_value
#print axioms primal_hasProd_iff
#print axioms limit_hasProd_iff
#print axioms operator_hasProd_iff
#print axioms summable_occurrence
#print axioms primal_summable
#print axioms limit_summable
#print axioms primal_multipliable
#print axioms limit_multipliable
#print axioms operator_tprod_eq
#print axioms normalized_hasProd

end HilbertPolya.Spectral.Translation.OperatorXiDeterminant
