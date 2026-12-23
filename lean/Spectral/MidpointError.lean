import Spectral.GridIntegral
import Spectral.GridTransfer
import Spectral.GridLimit
import Spectral.GridCDF
import Spectral.PrimeMass

/-! The whole contribution of finite selection and of replacing the
smooth profile by trimmed cells is negligible on the detection scale. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter
variable {q J : ℕ} {L : ℝ} {F G : ℕ → ℝ → ℝ}

theorem grid_error (hq : q.Prime) (hJ : 100000 ≤ J) (hL : 0 ≤ L)
    (hf : ∀ᶠ l in atTop, Profile q J l (F l) L) :
    Small q J (fun l u => weighted (samples q J F) l u - finiteSum q J l (F l) u) := by
  intro c hc
  filter_upwards [hf,loss_small hq hJ hL hc] with l hprof hlim
  obtain ⟨hi,he⟩ := grid_integral hq hprof
  obtain ⟨ha,hb⟩ := sum_error q J l _ _ hi
  simp only [exchange_grid]
  refine ⟨ha,hb.trans (le_trans ?_ hlim)⟩
  have hloss := (integral_nonneg (fun x => abs_nonneg _)).trans he
  exact (mul_le_mul_of_nonneg_left he (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (prime_mass hq) hloss)

def distributed (q : ℕ) (G : ℕ → ℝ → ℝ) (l : ℕ) := cdfWeight q (G l)

def Certified (b : Selection q J) (G : ℕ → ℝ → ℝ) (l : ℕ) : Prop :=
  let w := samples q J (distributed q G) l
  ∃ (hl : 0 < l) (boxes : Fin (cellCount q J l) → ↥(shifts l) → GreedyCost.Box),
    (∀ i, b.shift l i = pickedShift hl (boxes i)) ∧
    ∀ i j, (boxes i j).Encloses (∫ u in bandDomain q J l,
      (prefixState b l w i.castSucc u + (h q J l i j u - rowMean q J l w i u)) ^ 2)
        (tolerance q J l)

theorem choice_grid (hq : q.Prime) (hJ : 100000 ≤ J) (hL : 0 ≤ L)
    (hg : ∀ᶠ l in atTop, CDF q l (G l) L) {b : Selection q J}
    (hb : ∀ᶠ l in atTop, Certified b G l) :
    Small q J (fun l u => selected b l u - finiteSum q J l (distributed q G l) u) := by
  have hf : ∀ᶠ l in atTop, Profile q J l (distributed q G l) (2*L) := by
    filter_upwards [hg,eventually_ge_atTop 2] with l h hl
    exact h.profile hq hl
  have hc : ∀ᶠ l in atTop, Chosen b (samples q J (distributed q G)) l := by
    filter_upwards [hg,hf,hb,eventually_ge_atTop 2] with l h hp hx hl
    obtain ⟨pos,boxes,hs,he⟩ := hx
    exact ⟨pos,boxes,fun _ _ _ => (hp.range _).1,h.sum_mid hq hl,hs,he⟩
  exact combine_errors (choice_error hq hJ hc)
    (h := fun l => finiteSum q J l (distributed q G l))
    (grid_error hq hJ (by positivity) hf)

theorem to_approx (hq : q.Prime) (hJ : 100000 ≤ J) (hL : 0 ≤ L)
    (hg : ∀ᶠ l in atTop, CDF q l (G l) L) {b : Selection q J}
    (hb : ∀ᶠ l in atTop, Certified b G l)
    (tail : Small q J (fun l u => finiteSum q J l (distributed q G l) u -
      smooth q J (bandTime q J l) u)) :
    ∀ᶠ l : ℕ in atTop,
      IntegrableOn (fun u => |selected b l u - smooth q J (bandTime q J l) u|) (bandDomain q J l) ∧
      (∫ u in bandDomain q J l, |selected b l u - smooth q J (bandTime q J l) u|) ≤
        1 / bandM q J l := by
  have e := combine_errors (choice_grid hq hJ hL hg hb)
    (h := fun l => smooth q J (bandTime q J l)) tail
  exact (e 1 one_pos).mono fun _ h => ⟨h.1.abs,h.2⟩

#print axioms grid_error
#print axioms choice_grid
#print axioms to_approx
end HilbertPolya.Spectral.PrimeBands
