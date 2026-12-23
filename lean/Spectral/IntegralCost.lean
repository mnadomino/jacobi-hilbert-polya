import Spectral.GreedyCost
import Spectral.PrimeBands

/-! Detection §6.1. A single midpoint choice per row compares integrated
costs. The weighted average identity is applied to real values before
integration, so only uncentered squares occur in the upper bound. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.IntegralCost
open MeasureTheory
open GreedyCost (Box pick pick_min)

variable {ι : Type*} [Fintype ι] {n : ℕ} {η : ℝ}

def mean (w : ι → ℝ) (x : ι → ℝ → ℝ) (u : ℝ) : ℝ :=
  GreedyCost.mean w (fun j => x j u)

def cost (w : ι → ℝ) (x : ι → ℝ → ℝ) (s : ℝ → ℝ) (j : ι) (u : ℝ) : ℝ :=
  (s u + (x j u - mean w x u)) ^ 2

private theorem pointwise (w : ι → ℝ) (x : ι → ℝ → ℝ) (s : ℝ → ℝ)
    (ht : ∑ j, w j = 1) (u : ℝ) :
    ∑ j, w j * cost w x s j u ≤ s u ^ 2 + ∑ j, w j * (x j u) ^ 2 := by
  have h := GreedyCost.average w (fun j => x j u) (s u) ht
  rw [GreedyCost.variance _ _ ht] at h
  simp only [GreedyCost.cost, Real.norm_eq_abs, sq_abs] at h
  exact h.le.trans (add_le_add_right (sub_le_self _ (sq_nonneg _)) _)

private theorem weighted_integral (D : Set ℝ) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ j, IntegrableOn (f j) D) :
    (∫ u in D, ∑ j, w j * f j u) = ∑ j, w j * ∫ u in D, f j u := by
  unfold IntegrableOn at hf
  rw [integral_finsetSum Finset.univ (f := fun j u => w j * f j u)
    (fun j _ => (hf j).const_mul (w j))]
  simp only [integral_const_mul]

theorem average (D : Set ℝ) (w : ι → ℝ) (x : ι → ℝ → ℝ) (s : ℝ → ℝ)
    (ht : ∑ j, w j = 1)
    (hx : ∀ j, IntegrableOn (fun u => (x j u) ^ 2) D)
    (hstate : IntegrableOn (fun u => s u ^ 2) D)
    (hcost : ∀ j, IntegrableOn (cost w x s j) D) :
    (∑ j, w j * ∫ u in D, cost w x s j u) ≤
      (∫ u in D, s u ^ 2) + ∑ j, w j * ∫ u in D, (x j u) ^ 2 := by
  rw [← weighted_integral D w _ hcost, ← weighted_integral D w _ hx]
  unfold IntegrableOn at hx hstate hcost
  have hi := integrable_finsetSum Finset.univ (fun j _ => (hx j).const_mul (w j))
  rw [← integral_add hstate hi]
  exact integral_mono (integrable_finsetSum Finset.univ
    (fun j _ => (hcost j).const_mul (w j))) (hstate.add hi) (pointwise w x s ht)

private theorem telescope (f : Fin (n + 1) → ℝ) (hz : f 0 = 0) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [hz, zero_add, add_comm] at h
  rw [Finset.sum_sub_distrib, h, add_sub_cancel_right]

variable [LinearOrder ι] [Nonempty ι]

/-- The enclosures concern whole integrals over D. The tolerance therefore
enters once per row, independently of the volume of D. -/
theorem run_variance (D : Set ℝ) (w : Fin n → ι → ℝ) (x : Fin n → ι → ℝ → ℝ)
    (s : Fin (n + 1) → ℝ → ℝ) (b : Fin n → ι → Box)
    (hw : ∀ i j, 0 ≤ w i j) (ht : ∀ i, ∑ j, w i j = 1)
    (hz : ∀ u, s 0 u = 0)
    (hs : ∀ (i : Fin n) u, s i.succ u =
      s i.castSucc u + (x i (pick (b i)) u - mean (w i) (x i) u))
    (hc : ∀ i j, (b i j).Encloses (∫ u in D, cost (w i) (x i) (s i.castSucc) j u) η)
    (hx : ∀ i j, IntegrableOn (fun u => (x i j u) ^ 2) D)
    (hstate : ∀ t, IntegrableOn (fun u => s t u ^ 2) D)
    (hcost : ∀ i j, IntegrableOn (cost (w i) (x i) (s i.castSucc) j) D) :
    (∫ u in D, ((∑ i, x i (pick (b i)) u) - ∑ i, mean (w i) (x i) u) ^ 2) ≤
      n * η + ∑ i, ∑ j, w i j * ∫ u in D, (x i j u) ^ 2 := by
  have total (u : ℝ) :
      (∑ i, x i (pick (b i)) u) - ∑ i, mean (w i) (x i) u = s (Fin.last n) u := by
    simpa only [hs, add_sub_cancel_left, Finset.sum_sub_distrib] using
      telescope (fun t => s t u) (hz u)
  let energy (t : Fin (n + 1)) := ∫ u in D, s t u ^ 2
  have inc (i : Fin n) : energy i.succ - energy i.castSucc ≤
      η + ∑ j, w i j * ∫ u in D, (x i j u) ^ 2 := by
    let c (j : ι) := ∫ u in D, cost (w i) (x i) (s i.castSucc) j u
    have h : ∑ j, w i j * c (pick (b i)) ≤ ∑ j, w i j * (c j + η) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Box.compare (hc i _) (hc i j) (pick_min (b i) j)) (hw i j)
    rw [← Finset.sum_mul, ht i, one_mul] at h
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht i, one_mul] at h
    have ha : ∑ j, w i j * c j ≤ energy i.castSucc +
        ∑ j, w i j * ∫ u in D, (x i j u) ^ 2 :=
      average D (w i) (x i) (s i.castSucc) (ht i) (hx i) (hstate _) (hcost i)
    have he : energy i.succ = c (pick (b i)) := by simp only [energy, hs, c, cost]
    rw [he]
    linarith only [h, ha]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => inc i
  rw [telescope energy (by simp [energy, hz]), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [total]
  exact h

#check average
#check run_variance
#print axioms average
#print axioms run_variance
end HilbertPolya.Spectral.IntegralCost
