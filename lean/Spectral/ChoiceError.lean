import Spectral.BandEnergy
import Spectral.EnergyLimit
import Spectral.SelectedEnergy

/-! Detection §6.1. Pay the entire finite-choice error before the
Gaussian comparison. The selection must be the same one for which
the exceptional length is eventually tested. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter
variable {q J l : ℕ}

abbrev Weights (q J : ℕ) := ∀ l : ℕ, Fin (cellCount q J l) → ℤ → ℝ
def weighted (w : Weights q J) (l : ℕ) (u : ℝ) :=
  ∑ i, ∑ j ∈ shifts l, w l i j * h q J l i j u

def tolerance (q J l : ℕ) : ℝ := (bandM q J l ^ 4)⁻¹ / (2 * cellCount q J l)

def Chosen (b : Selection q J) (w : Weights q J) (l : ℕ) : Prop :=
  ∃ (hl : 0 < l) (boxes : Fin (cellCount q J l) → ↥(shifts l) → GreedyCost.Box),
    (∀ i, ∀ j ∈ shifts l, 0 ≤ w l i j) ∧
    (∀ i, ∑ j ∈ shifts l, w l i j = 1) ∧
    (∀ i, b.shift l i = pickedShift hl (boxes i)) ∧
    ∀ i j, (boxes i j).Encloses (∫ u in bandDomain q J l,
      (prefixState b l (w l) i.castSucc u +
        (h q J l i j u - rowMean q J l (w l) i u)) ^ 2) (tolerance q J l)

theorem choice_error (hq : q.Prime) (hJ : 100000 ≤ J)
    {b : Selection q J} {w : Weights q J} (hc : ∀ᶠ l in atTop, Chosen b w l) :
    Small q J (fun l u => selected b l u - weighted w l u) := by
  intro c cpos
  filter_upwards [hc, energy_small hq hJ cpos] with l hl hlim
  obtain ⟨hl,boxes,hw,ht,hpick,hcost⟩ := hl
  let f := fun u => selected b l u - weighted w l u
  let D := bandDomain q J l
  have : IsFiniteMeasure (volume.restrict D) := by
    unfold D bandDomain
    infer_instance
  have hL : MemLp f 2 (volume.restrict D) := memLp_selected_sub_weighted b hq hJ hl (w l)
  have hf : IntegrableOn f D := hL.integrable (by norm_num)
  have hf2 : IntegrableOn (fun u => f u ^ 2) D := by
    simpa [IntegrableOn] using hL.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine ⟨hf, ?_⟩
  have hp := hq.pos
  have hm : 0 < bandM q J l := by unfold bandM; positivity
  have hn : 0 < (cellCount q J l : ℝ) := by unfold cellCount; positivity
  have htolerance : (cellCount q J l : ℝ) * tolerance q J l ≤ (bandM q J l ^ 4)⁻¹ := by
    rw [tolerance, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [mul_pos hn (inv_pos.mpr (pow_pos hm 4))]
  have e := (selected_energy b hq hJ hl (w l) boxes hw ht hpick hcost).trans
    (add_le_add_left htolerance _)
  have hl2 := (band_cauchy hq hl hf hf2).trans
    (mul_le_mul_of_nonneg_left e measureReal_nonneg)
  exact le_of_sq_le_sq (hl2.trans hlim.le) (by positivity)

/-- The two analytic errors left after the finite selection are
measured against the same middle function on the whole band. -/
theorem approximation (hq : q.Prime) (hJ : 100000 ≤ J)
    {b : Selection q J} {w : Weights q J} (hc : ∀ᶠ l in atTop, Chosen b w l)
    (truncated : ℕ → ℝ → ℝ)
    (grid : Small q J (fun l u => weighted w l u - truncated l u))
    (tail : Small q J (fun l u => truncated l u - smooth q J (bandTime q J l) u)) :
    ∀ᶠ l : ℕ in atTop,
      IntegrableOn (fun u => |selected b l u - smooth q J (bandTime q J l) u|) (bandDomain q J l) ∧
      (∫ u in bandDomain q J l, |selected b l u - smooth q J (bandTime q J l) u|) ≤
        1 / bandM q J l := by
  have e := combine_errors (combine_errors (choice_error hq hJ hc) grid)
    (h := fun l => smooth q J (bandTime q J l)) tail
  exact (e 1 one_pos).mono fun _ h => ⟨h.1.abs,h.2⟩

#print axioms choice_error
#print axioms approximation
end HilbertPolya.Spectral.PrimeBands
