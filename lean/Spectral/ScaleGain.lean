import Spectral.SingleVariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Detection, paper/detection.tex lines 1–25 and 350–367. At fixed q and J
the strict rate gap absorbs both the band threshold and the pointwise
approximation error. No estimate for the exceptional set is used here.
-/

noncomputable section
namespace HilbertPolya.Spectral

open Filter

def bandM (q J l : ℕ) : ℝ := ((q : ℝ)^l)^J

def bandTime (q J l : ℕ) : ℝ := Real.log (bandM q J l ^ 2 * ((q : ℝ)^l)^100)

private theorem bandTime_eq {q J l : ℕ} (hq : q.Prime) :
    bandTime q J l = (2 * (J : ℝ) + 100) * (l * Real.log q) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  unfold bandTime bandM
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  push_cast
  ring

theorem bandTime_atTop {q J : ℕ} (hq : q.Prime) :
    Tendsto (bandTime q J) atTop atTop := by
  have hp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hd : 0 < 2 * (J : ℝ) + 100 := by positivity
  exact ((tendsto_natCast_atTop_atTop.atTop_mul_const hp).const_mul_atTop hd).congr
    fun l => (bandTime_eq hq).symm

private theorem log_bandM {q J l : ℕ} (hq : q.Prime) :
    Real.log (bandM q J l) = -(-1 / 2 + 50 * deficitKappa J) * bandTime q J l := by
  have hd : 0 < 2 * (J : ℝ) + 100 := by positivity
  have ha : -(-1 / 2 + 50 * deficitKappa J) * (2 * (J : ℝ) + 100) = J := by
    rw [neg_mul, add_mul, mul_assoc 50, deficitKappa, div_mul_cancel₀ _ hd.ne']
    ring
  rw [bandTime_eq hq, ← mul_assoc, ha, bandM, Real.log_pow, Real.log_pow]

/-- Keeping the constant term avoids division by log m, even for J = 0. -/
theorem band_gain {q J : ℕ} (hq : q.Prime) {ρ c : ℝ}
    (hρ : -1/2 + 50 * deficitKappa J < ρ) (hc : 0 < c) :
    ∀ᶠ l : ℕ in atTop, 6 * Real.log (bandM q J l) / bandM q J l + 1 / bandM q J l <
      c * Real.exp (ρ * bandTime q J l) := by
  let a := -1 / 2 + 50 * deficitKappa J
  let b := ρ - a
  have hb : 0 < b := sub_pos.mpr hρ
  have hlim : Tendsto (fun T : ℝ =>
      (-6 * a) * (T * Real.exp (-b * T)) + Real.exp (-b * T)) atTop (nhds 0) := by
    simpa only [Real.rpow_one, Real.rpow_zero, one_mul, mul_zero, add_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).const_mul (-6 * a)).add
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 b hb)
  filter_upwards [(hlim.comp (bandTime_atTop (J := J) hq)).eventually (gt_mem_nhds hc)]
    with l hl
  let T := bandTime q J l
  have hm : 0 < bandM q J l := by
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    unfold bandM
    positivity
  have hlog : Real.log (bandM q J l) = -a * T := log_bandM hq
  have hexp : -b * T + ρ * T = -Real.log (bandM q J l) := by
    rw [hlog]
    unfold b
    ring
  have he : (bandM q J l)⁻¹ = Real.exp (-b * T) * Real.exp (ρ * T) := by
    rw [← Real.exp_add, hexp, Real.exp_neg, Real.exp_log hm]
  calc
    _ = ((-6 * a) * (T * Real.exp (-b * T)) + Real.exp (-b * T)) *
        Real.exp (ρ * T) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, he, hlog]
      ring
    _ < _ := mul_lt_mul_of_pos_right hl (Real.exp_pos _)

#check bandTime_atTop
#check band_gain
#print axioms bandTime_atTop
#print axioms band_gain

end HilbertPolya.Spectral
