import Spectral.OuterLength
import Spectral.ExceptionalCover

/-! Chapter 30 §2. Read the actual weighted primes on the two frozen
log bands. The fixed-band theorem of H is isolated as an input. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real
open scoped Topology

def bandX (q J l : ℕ) := bandM q J l ^ 2 * ((q : ℝ)^l)^100

def logMass (I : Set ℝ) (w x : ℝ) :=
  ∑' p : ℕ, if p.Prime ∧ log p + log x + w ∈ I then weight p else 0

/-- Fixed finite unions of closed intervals, with a fixed log translation. -/
def FixedBands : Prop :=
  ∀ (s : Finset ℝ) (lo hi : ℝ → ℝ) (w : ℝ),
    Tendsto (logMass (⋃ i ∈ s, Icc (lo i) (hi i)) w) (𝓝[>] 0)
      (𝓝 (volume.real (⋃ i ∈ s, Icc (lo i) (hi i))))

variable {q J l : ℕ} (s : Selection q J)

theorem bandX_pos (hq : q.Prime) : 0 < bandX q J l := by
  have h := hq.pos
  unfold bandX bandM
  positivity

theorem band_exp (hq : q.Prime) {z : ℝ} (hz : z ∈ bandDomain q J l) :
    exp z ∈ Icc ((q : ℝ)^l)⁻¹ ((q : ℝ)^l) := by
  have h := hq.pos
  rw [bandDomain_eq hq, ← Real.log_pow] at hz
  exact ⟨by rw [← Real.exp_log (show 0 < (q : ℝ)^l by positivity), ← exp_neg]
            exact exp_le_exp.mpr hz.1,
         (exp_le_exp.mpr hz.2).trans_eq (exp_log (by positivity))⟩

theorem first_query (hq : q.Prime) (hl : 0 < l) {z : ℝ} (hz : z ∈ bandDomain q J l) :
    logMass (log '' innerBand s l) 0 (exp z / bandX q J l) = selected s l z := by
  have hx : log (exp z / bandX q J l) = z - bandTime q J l := by
    rw [log_div (by positivity) (bandX_pos hq).ne', log_exp]; rfl
  have he (p : ℕ) : log p + log (exp z / bandX q J l) + 0 =
      log p - bandTime q J l + z := by rw [hx]; ring
  unfold logMass selected
  simp only [inner_log,he,mem_iUnion]
  apply tsum_eq_sum
  intro p hp
  apply ite_eq_right
  rintro ⟨hpr,i,hi⟩
  have h := prime_support hq (s.bounds l hl i) hz hpr (i := i) hi
  exact hp (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (mem_primes.mp h).2.2))

theorem first_surplus (hq : q.Prime) (hl : 0 < l) {z : ℝ} (hz : z ∈ exceptional s l) :
    bandM q J l * log q + 6 * log (bandM q J l) ≤
      bandM q J l * logMass (log '' innerBand s l) 0 (exp z / bandX q J l) := by
  have h := hq.pos
  have hm : 0 < bandM q J l := by unfold bandM; positivity
  rw [first_query s hq hl hz.1]
  have hc := mul_le_mul_of_nonneg_left hz.2 hm.le
  rw [mul_add,mul_div_cancel₀ _ hm.ne'] at hc
  exact hc

/-- Convert a finite collection of log intervals to the real-indexed
format using distinct natural numbers as labels. -/
theorem FixedBands.finite (h : FixedBands) {n : ℕ} (a b : Fin n → ℝ) (w : ℝ) :
    Tendsto (logMass (⋃ i, Icc (a i) (b i)) w) (𝓝[>] 0)
      (𝓝 (volume.real (⋃ i, Icc (a i) (b i)))) := by
  let f := fun i : Fin n => (i.val : ℝ)
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
  let L := Function.extend f a (fun _ => 0)
  let U := Function.extend f b (fun _ => 0)
  have he : (⋃ i ∈ Finset.univ.image f, Icc (L i) (U i)) = ⋃ i, Icc (a i) (b i) := by
    ext y
    simp [L,U,hf.extend_apply]
  simpa only [he] using h (Finset.univ.image f) L U w

theorem second_surplus (fixed : FixedBands) (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l)
    (hm : 16 ≤ bandM q J l) {H : ℝ} {I : Set ℝ}
    (hI : H + 7/64 ≤ volume.real I)
    (lim : Tendsto (logMass I (bandTime q J l)) (𝓝[>] 0) (𝓝 (volume.real I))) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), bandM q J l * log q + H + 1/10 <
      bandM q J l * logMass (log '' innerBand s l) 0 x +
        logMass I (bandTime q J l) x := by
  have lim' : Tendsto (logMass (log '' innerBand s l) 0) (𝓝[>] 0)
      (𝓝 (volume.real (log '' innerBand s l))) := by
    rw [inner_log]
    simp only [cell_endpoints]
    exact fixed.finite _ _ _
  apply ((lim'.const_mul (bandM q J l)).add lim).eventually (lt_mem_nhds ?_)
  rw [inner_length s hq hJ hl]
  have hpos : 0 < bandM q J l := by linarith
  have loss := mul_le_mul_of_nonneg_left (outer_trim_le hq hJ hl) hpos.le
  have small : bandM q J l * (bandM q J l ^ 3)⁻¹ ≤ 1/256 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm 2) hpos.le]
  linarith

#check first_surplus
#check second_surplus
#print axioms bandX_pos
#print axioms band_exp
#print axioms first_query
#print axioms first_surplus
#print axioms FixedBands.finite
#print axioms second_surplus
end HilbertPolya.Spectral.PrimeBands
