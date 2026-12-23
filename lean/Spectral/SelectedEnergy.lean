import Spectral.IntegralCost
import Spectral.PrimeEnergy

/-! Detection §6.1. Compare the selected prime sum with the weighted cells
on one closed band. The boxes enclose whole integrals at the actual prefix
of the selection. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory
open GreedyCost (Box pick)

variable {q J l : ℕ} {η : ℝ}

def shifts (l : ℕ) : Finset ℤ := Finset.Ico (-(l : ℤ)) l

theorem shifts_nonempty (hl : 0 < l) : Nonempty ↥(shifts l) :=
  ⟨⟨0, Finset.mem_Ico.mpr (by omega)⟩⟩

def pickedShift (hl : 0 < l) (boxes : ↥(shifts l) → Box) : ℤ :=
  letI := shifts_nonempty hl
  (pick boxes).val

def rowMean (q J l : ℕ) (w : Fin (cellCount q J l) → ℤ → ℝ)
    (i : Fin (cellCount q J l)) (u : ℝ) : ℝ :=
  ∑ j ∈ shifts l, w i j * h q J l i j u

def prefixState (b : Selection q J) (l : ℕ) (w : Fin (cellCount q J l) → ℤ → ℝ)
    (t : Fin (cellCount q J l + 1)) (u : ℝ) : ℝ :=
  ∑ i : Fin (cellCount q J l) with i.val < t.val,
    (h q J l i (b.shift l i) u - rowMean q J l w i u)

private theorem prefix_step (b : Selection q J) (w : Fin (cellCount q J l) → ℤ → ℝ)
    (i : Fin (cellCount q J l)) (u : ℝ) :
    prefixState b l w i.succ u = prefixState b l w i.castSucc u +
      (h q J l i (b.shift l i) u - rowMean q J l w i u) := by
  have he : (Finset.univ.filter fun r : Fin (cellCount q J l) => r.val < i.succ.val) =
      insert i (Finset.univ.filter fun r => r.val < i.castSucc.val) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  unfold prefixState
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem rowMean_eq (w : Fin (cellCount q J l) → ℤ → ℝ)
    (i : Fin (cellCount q J l)) (u : ℝ) :
    IntegralCost.mean (fun j : ↥(shifts l) => w i j)
      (fun j => h q J l i j) u = rowMean q J l w i u :=
  Finset.sum_coe_sort (shifts l) (fun j => w i j * h q J l i j u)

private theorem sq_integrable {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun u => f u ^ 2) μ := by
  simpa using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private theorem cell_memLp (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (i : Fin (cellCount q J l)) (j : ℤ) :
    MemLp (h q J l i j) 2 (volume.restrict (bandDomain q J l)) := by
  apply (integrable_norm_rpow_iff (integrableOn_h i j).aestronglyMeasurable
    two_ne_zero ENNReal.ofNat_ne_top).mp
  simpa [IntegrableOn] using integrableOn_h_sq hq hJ hl i j

private theorem row_memLp (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (w : Fin (cellCount q J l) → ℤ → ℝ) (i : Fin (cellCount q J l)) :
    MemLp (rowMean q J l w i) 2 (volume.restrict (bandDomain q J l)) :=
  memLp_finsetSum (shifts l) fun j _ => (cell_memLp hq hJ hl i j).const_mul (w i j)

theorem memLp_selected_sub_weighted (b : Selection q J) (hq : q.Prime)
    (hJ : 100000 ≤ J) (hl : 0 < l) (w : Fin (cellCount q J l) → ℤ → ℝ) :
    MemLp (fun u => selected b l u - ∑ i, ∑ j ∈ shifts l, w i j * h q J l i j u)
      2 (volume.restrict (bandDomain q J l)) := by
  have hs := memLp_finsetSum Finset.univ fun i _ => cell_memLp hq hJ hl i (b.shift l i)
  have hm := memLp_finsetSum Finset.univ fun i _ => row_memLp hq hJ hl w i
  refine (hs.sub hm).ae_eq ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (bandDomain q J l) from measurableSet_Icc)]
    with u hu
  rw [selected_eq_sum_h b hq hl hu]
  rfl

/-- The least midpoint is taken over the full interval [-l,l), including
shifts of weight zero. No integrability premises are required. -/
theorem selected_energy (b : Selection q J) (hq : q.Prime) (hJ : 100000 ≤ J) (hl : 0 < l)
    (w : Fin (cellCount q J l) → ℤ → ℝ)
    (boxes : Fin (cellCount q J l) → ↥(shifts l) → Box)
    (hw : ∀ i, ∀ j ∈ shifts l, 0 ≤ w i j) (ht : ∀ i, ∑ j ∈ shifts l, w i j = 1)
    (hpick : ∀ i, b.shift l i = pickedShift hl (boxes i))
    (hc : ∀ i j, (boxes i j).Encloses (∫ u in bandDomain q J l,
      (prefixState b l w i.castSucc u + (h q J l i j u - rowMean q J l w i u)) ^ 2) η) :
    (∫ u in bandDomain q J l,
      (selected b l u - ∑ i, ∑ j ∈ shifts l, w i j * h q J l i j u) ^ 2) ≤
      cellCount q J l * η + volume.real (bandDomain q J l) *
        (4 * bandTime q J l ^ 2 / (bandM q J l ^ 2 * ((q : ℝ)^l)^94)) := by
  let _ := shifts_nonempty hl
  let x := fun (i : Fin (cellCount q J l)) (j : ↥(shifts l)) => h q J l i j
  let v := fun (i : Fin (cellCount q J l)) (j : ↥(shifts l)) => w i j
  have hp (i) : b.shift l i = (pick (boxes i)).val := hpick i
  have hm (i u) : IntegralCost.mean (v i) (x i) u = rowMean q J l w i u :=
    rowMean_eq w i u
  have hs (t) : MemLp (prefixState b l w t) 2 (volume.restrict (bandDomain q J l)) := by
    unfold prefixState
    exact memLp_finsetSum _ fun i _ =>
      (cell_memLp hq hJ hl i (b.shift l i)).sub (row_memLp hq hJ hl w i)
  have hv := IntegralCost.run_variance (η := η) (bandDomain q J l) v x
    (prefixState b l w) boxes (fun i j => hw i j j.property)
    (fun i => (Finset.sum_coe_sort (shifts l) (w i)).trans (ht i))
    (by simp [prefixState])
    (by
      intro i u
      rw [prefix_step, hp, hm])
    (by
      intro i j
      simp only [IntegralCost.cost, hm]
      exact hc i j)
    (fun i j => integrableOn_h_sq hq hJ hl i j)
    (fun t => sq_integrable (hs t))
    (by
      intro i j
      unfold IntegralCost.cost
      simp only [hm]
      exact sq_integrable ((hs i.castSucc).add
        ((cell_memLp hq hJ hl i j).sub (row_memLp hq hJ hl w i))))
  refine le_trans (le_of_eq ?_) (hv.trans (add_le_add_right ?_ _))
  · apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp only [selected_eq_sum_h b hq hl hu, hp, hm, rowMean, x]
  · have he (i : Fin (cellCount q J l)) :
        (∑ j, v i j * ∫ u in bandDomain q J l, x i j u ^ 2) =
        ∑ j ∈ shifts l, w i j * ∫ u in bandDomain q J l, h q J l i j u ^ 2 :=
      Finset.sum_coe_sort (shifts l)
        (fun j => w i j * ∫ u in bandDomain q J l, h q J l i j u ^ 2)
    simp only [he]
    exact weighted_integral_h_sq_bound hq hJ hl hw ht

#check memLp_selected_sub_weighted
#print axioms memLp_selected_sub_weighted
#check selected_energy
#print axioms selected_energy
end HilbertPolya.Spectral.PrimeBands
