import Spectral.OperatorXiDeterminant
import Spectral.XiPairFinite
import Spectral.XiQuotientNormalized
import Mathlib.Order.Filter.AtTopBot.Finset

/-! Pair the actual finite divisor without changing multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section

open Complex Filter Finset
open scoped Topology Classical

namespace HilbertPolya.Spectral.Translation.OperatorXiDeterminant

open Arithmetic PrimeBands

private def asZero (s : Representative) : XiZeros := ⟨s.val, s.property.1⟩

private theorem asZero_inj : Function.Injective asZero := fun _ _ h =>
  Subtype.ext (congrArg (fun z : XiZeros => z.val) h)

def positiveCut (R : ℝ) : Finset Representative :=
  (roots R).preimage asZero asZero_inj.injOn

def occurrenceCut (R : ℝ) : Finset Occurrence :=
  (positiveCut R).sigma (fun s => (Finset.univ : Finset (Fin (XiOrder s.val))))

@[simp] theorem mem_positiveCut (R : ℝ) (s : Representative) :
    s ∈ positiveCut R ↔ ‖s.val‖ ≤ 4 * R := by
  rw [positiveCut, Finset.mem_preimage, mem_roots]
  rfl

@[simp] theorem mem_occurrenceCut (R : ℝ) (i : Occurrence) :
    i ∈ occurrenceCut R ↔ ‖repPair i‖ ≤ 4 * R := by
  simp [occurrenceCut, repPair]

theorem occurrenceCut_tendsto : Tendsto occurrenceCut atTop atTop := by
  refine tendsto_atTop_finset_of_monotone
    (fun R T h i hi => (mem_occurrenceCut T i).2 ?_) ?_
  · exact (mem_occurrenceCut R i).1 hi |>.trans (by linarith)
  · intro i
    exact ⟨‖repPair i‖, (mem_occurrenceCut _ _).2 (by linarith [norm_nonneg (repPair i)])⟩

private theorem normalizedCut_linear (R : ℝ) (z : ℂ) :
    normalizedCut R z = ∏ s ∈ roots R, (1 - z / s.val) ^ XiOrder s := by
  unfold normalizedCut removed
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← div_pow]
  have hne : s.val ≠ 0 := Xi_off _ s.property ∘ congrArg Complex.re
  congr 1
  simp only [coord, mul_zero, add_zero]
  field_simp [hne, Complex.I_ne_zero]
  ring

private theorem prod_flip (R : ℝ) (f : XiZeros → ℂ) :
    (∏ s ∈ (roots R).filter (fun s => ¬ 0 < s.val.re), f s) =
      ∏ s ∈ (roots R).filter (fun s => 0 < s.val.re), f (flip s) := by
  have hne (s : XiZeros) : s.val.re ≠ 0 := Xi_off _ s.property
  have hpn (s : XiZeros) (hs : ¬ 0 < s.val.re) : 0 < (flip s).val.re := by
    change 0 < (-s.val).re
    rw [Complex.neg_re]
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hs) (hne s))
  have hnp (s : XiZeros) (hs : 0 < s.val.re) : ¬ 0 < (flip s).val.re := by
    change ¬ 0 < (-s.val).re
    rw [Complex.neg_re]
    linarith
  refine Finset.prod_bij' (fun s _ => flip s) (fun s _ => flip s) ?_ ?_
    (fun s _ => flip_flip s) (fun s _ => flip_flip s) ?_
  · intro s hs
    obtain ⟨h, hn⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨(flip_mem s R).2 h, hpn s hn⟩
  · intro s hs
    obtain ⟨h, hn⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨(flip_mem s R).2 h, hnp s hn⟩
  · intro s _
    rw [PrimeBands.flip_flip]

private theorem product_positive (R : ℝ) (f : XiZeros → ℂ) :
    (∏ s ∈ (roots R).filter (fun s => 0 < s.val.re), f s) =
      ∏ s ∈ positiveCut R, f (asZero s) := by
  refine Finset.prod_bij (fun s hs => (⟨s.val, s.property, (Finset.mem_filter.mp hs).2⟩ : Representative))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    exact (mem_positiveCut _ _).2 ((mem_roots _ _).1 (Finset.mem_filter.mp hs).1)
  · intro s _ t _ h
    exact Subtype.ext (congrArg (fun z : Representative => z.val) h)
  · intro s hs
    exact ⟨asZero s, Finset.mem_filter.mpr ⟨(mem_roots _ _).2 ((mem_positiveCut _ s).1 hs),
      s.property.2⟩, rfl⟩

theorem normalizedCut_paired (R : ℝ) (z : ℂ) :
    normalizedCut R z = ∏ i ∈ occurrenceCut R, (1 - z ^ 2 * ((repPair i) ^ 2)⁻¹) := by
  rw [normalizedCut_linear,
    ← Finset.prod_filter_mul_prod_filter_not (roots R) (fun s => 0 < s.val.re),
    prod_flip, ← Finset.prod_mul_distrib, product_positive]
  let f (s : Representative) := 1 - z ^ 2 * (s.val ^ 2)⁻¹
  calc
    _ = ∏ s ∈ positiveCut R, f s ^ XiOrder s.val := by
      refine Finset.prod_congr rfl fun s _ => ?_
      have hne : s.val ≠ 0 := Xi_off _ s.property.1 ∘ congrArg Complex.re
      simp only [asZero, PrimeBands.flip, XiOrder_neg]
      rw [← mul_pow]
      congr 1
      dsimp [f]
      field_simp [hne]
      ring
    _ = _ := prod_pow_eq_prod_sigma (positiveCut R) (fun s : Representative => XiOrder s.val) f
#print axioms occurrenceCut_tendsto
#print axioms normalizedCut_paired

end HilbertPolya.Spectral.Translation.OperatorXiDeterminant