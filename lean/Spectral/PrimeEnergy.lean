import Spectral.PrimeCells
import Spectral.PrimeSpacing

/-! Detection §6.1. Squared energy of the prime cells on the closed band. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set
open scoped Classical

variable {q J l : ℕ}

theorem h_sq_eq (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (i : Fin (cellCount q J l)) (j : ℤ) (u : ℝ) :
    h q J l i j u ^ 2 = ∑ p ∈ primes q J l,
      if Real.log p - bandTime q J l + u ∈ trimmed q J l i j then weight p ^ 2 else 0 := by
  unfold h
  apply sum_indicator_sq
  intro p hp r hr
  obtain ⟨hp', _, hpU⟩ := mem_primes.mp hp
  obtain ⟨hr', _, hrU⟩ := mem_primes.mp hr
  exact translated_cell_unique hq hJ hl i j hp'.pos hpU hr'.pos hrU

/-- After exchanging the prime and cell sums, a prime is charged at most once. -/
theorem sum_h_sq_le (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (s : Finset ℤ) (u : ℝ) :
    (∑ i, ∑ j ∈ s, h q J l i j u ^ 2) ≤ ∑ p ∈ primes q J l, weight p ^ 2 := by
  simp only [h_sq_eq hq hJ hl]
  rw [← Finset.sum_product', Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  let x := Real.log p - bandTime q J l + u
  let t := (Finset.univ : Finset (Fin (cellCount q J l))) ×ˢ s
  by_cases hx : ∃ a ∈ t, x ∈ trimmed q J l a.1 a.2
  · obtain ⟨a, ha, hxa⟩ := hx
    rw [Finset.sum_eq_single_of_mem a ha, ite_eq_left hxa]
    intro b _ hne
    exact ite_eq_right fun hxb => Set.disjoint_left.mp
      (trimmed_disjoint (i := b.1) (j := b.2) (k := a.1) (r := a.2) hq hne) hxb hxa
  · rw [Finset.sum_eq_zero (fun a ha => ite_eq_right (fun hxa => hx ⟨a, ha, hxa⟩))]
    exact sq_nonneg _

theorem primes_weight_sq_le (hq : q.Prime) :
    ∑ p ∈ primes q J l, weight p ^ 2 ≤
      4 * bandTime q J l ^ 2 / (bandM q J l ^ 2 * ((q : ℝ)^l)^94) := by
  apply sum_weight_sq_le hq
  intro p hp
  exact ⟨(mem_primes.mp hp).1.pos, (mem_primes.mp hp).2⟩

variable {s : Finset ℤ} {w : Fin (cellCount q J l) → ℤ → ℝ}

theorem weighted_h_sq_le (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (hw : ∀ i, ∀ j ∈ s, 0 ≤ w i j) (ht : ∀ i, ∑ j ∈ s, w i j = 1) (u : ℝ) :
    (∑ i, ∑ j ∈ s, w i j * h q J l i j u ^ 2) ≤ ∑ p ∈ primes q J l, weight p ^ 2 := by
  refine le_trans ?_ (sum_h_sq_le hq hJ hl s u)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  exact mul_le_of_le_one_left (sq_nonneg _) ((Finset.single_le_sum (hw i) hj).trans_eq (ht i))

theorem weighted_h_sq_bound (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (hw : ∀ i, ∀ j ∈ s, 0 ≤ w i j) (ht : ∀ i, ∑ j ∈ s, w i j = 1) (u : ℝ) :
    (∑ i, ∑ j ∈ s, w i j * h q J l i j u ^ 2) ≤
      4 * bandTime q J l ^ 2 / (bandM q J l ^ 2 * ((q : ℝ)^l)^94) :=
  (weighted_h_sq_le hq hJ hl hw ht u).trans (primes_weight_sq_le hq)

private theorem integrableOn_cell_term (i : Fin (cellCount q J l)) (j : ℤ) (p : ℕ) (c : ℝ) :
    IntegrableOn (fun u => if Real.log p - bandTime q J l + u ∈ trimmed q J l i j
      then c else 0) (bandDomain q J l) := by
  have hm : MeasurableSet ((fun u => Real.log p - bandTime q J l + u) ⁻¹'
      trimmed q J l i j) :=
    measurableSet_Icc.preimage (measurable_const.add measurable_id)
  have hc : Integrable (fun _ : ℝ => c) (volume.restrict (bandDomain q J l)) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine (hc.indicator hm).congr (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : Real.log p - bandTime q J l + u ∈ trimmed q J l i j <;>
    simp [Set.indicator, hu]

theorem integrableOn_h (i : Fin (cellCount q J l)) (j : ℤ) :
    IntegrableOn (h q J l i j) (bandDomain q J l) := by
  unfold h IntegrableOn
  exact integrable_finsetSum _ fun p _ => integrableOn_cell_term i j p (weight p)

theorem integrableOn_h_sq (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (i : Fin (cellCount q J l)) (j : ℤ) :
    IntegrableOn (fun u => h q J l i j u ^ 2) (bandDomain q J l) := by
  simp only [h_sq_eq hq hJ hl, IntegrableOn]
  exact integrable_finsetSum _ fun p _ => integrableOn_cell_term i j p (weight p ^ 2)

theorem integrableOn_weighted_h_sq (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (s : Finset ℤ) (w : Fin (cellCount q J l) → ℤ → ℝ) :
    IntegrableOn (fun u => ∑ i, ∑ j ∈ s, w i j * h q J l i j u ^ 2)
      (bandDomain q J l) := by
  unfold IntegrableOn
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrableOn_h_sq hq hJ hl i j).const_mul (w i j)

theorem weighted_integral_h_sq_le (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (hw : ∀ i, ∀ j ∈ s, 0 ≤ w i j) (ht : ∀ i, ∑ j ∈ s, w i j = 1) :
    (∑ i, ∑ j ∈ s, w i j * ∫ u in bandDomain q J l, h q J l i j u ^ 2) ≤
      volume.real (bandDomain q J l) * ∑ p ∈ primes q J l, weight p ^ 2 := by
  have hi (i : Fin (cellCount q J l)) (j : ℤ) :
      Integrable (fun u => w i j * h q J l i j u ^ 2) (volume.restrict (bandDomain q J l)) :=
    (integrableOn_h_sq hq hJ hl i j).const_mul (w i j)
  have hr (i : Fin (cellCount q J l)) :=
    integrable_finsetSum s (fun j _ => hi i j)
  have hc : Integrable (fun _ : ℝ => ∑ p ∈ primes q J l, weight p ^ 2)
      (volume.restrict (bandDomain q J l)) := integrableOn_const measure_Icc_lt_top.ne
  have hle := integral_mono (integrableOn_weighted_h_sq hq hJ hl s w)
    hc (weighted_h_sq_le hq hJ hl hw ht)
  rw [integral_finsetSum _ (fun i _ => hr i), setIntegral_const, smul_eq_mul] at hle
  simp_rw [integral_finsetSum s (fun j _ => hi _ j), integral_const_mul] at hle
  exact hle

theorem weighted_integral_h_sq_bound (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (hw : ∀ i, ∀ j ∈ s, 0 ≤ w i j) (ht : ∀ i, ∑ j ∈ s, w i j = 1) :
    (∑ i, ∑ j ∈ s, w i j * ∫ u in bandDomain q J l, h q J l i j u ^ 2) ≤
      volume.real (bandDomain q J l) *
        (4 * bandTime q J l ^ 2 / (bandM q J l ^ 2 * ((q : ℝ)^l)^94)) :=
  (weighted_integral_h_sq_le hq hJ hl hw ht).trans
    (mul_le_mul_of_nonneg_left (primes_weight_sq_le hq) measureReal_nonneg)

#check h_sq_eq
#print axioms h_sq_eq
#check sum_h_sq_le
#print axioms sum_h_sq_le
#check primes_weight_sq_le
#print axioms primes_weight_sq_le
#check weighted_h_sq_le
#print axioms weighted_h_sq_le
#check weighted_h_sq_bound
#print axioms weighted_h_sq_bound
#check integrableOn_h
#print axioms integrableOn_h
#check integrableOn_h_sq
#print axioms integrableOn_h_sq
#check integrableOn_weighted_h_sq
#print axioms integrableOn_weighted_h_sq
#check weighted_integral_h_sq_le
#print axioms weighted_integral_h_sq_le
#check weighted_integral_h_sq_bound
#print axioms weighted_integral_h_sq_bound
end HilbertPolya.Spectral.PrimeBands
