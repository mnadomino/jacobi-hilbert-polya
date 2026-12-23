import Spectral.ScalarDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
Spectral pilot. Lean v4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
C594 §§1–2 in workstreams/2026-12-13-trace-deficit.md.
The two scalar bounds on |Im s| are hypotheses. Deriving them from the
translation group and the centered Gaussian estimate (1) is a separate step.
-/

noncomputable section
namespace HilbertPolya.Spectral

def deficitKappa (J : ℕ) : ℝ := 1 / (2 * (J : ℝ) + 100)

/-- d = λ / (2a') with λ = κ² / 200 and a' = 1 - λ / 2. -/
def gaussianD (κ : ℝ) : ℝ := (κ ^ 2 / 200) / (2 * (1 - (κ ^ 2 / 200) / 2))

theorem gaussianD_bounds {J : ℕ} (hJ : 100000 ≤ J) :
    0 ≤ gaussianD (deficitKappa J) ∧
    4 * gaussianD (deficitKappa J) ≤ deficitKappa J ^ 2 / 50 := by
  have hJ' : (100000 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hden : 0 < 2 * (J : ℝ) + 100 := by linarith only [hJ']
  have hk0 : 0 ≤ deficitKappa J := (div_pos one_pos hden).le
  have hk1 : deficitKappa J ≤ 1 := by
    unfold deficitKappa
    apply (div_le_iff₀ hden).mpr
    linarith only [hJ']
  have hk2 : deficitKappa J ^ 2 ≤ 1 := by
    simpa only [pow_two, one_mul] using mul_le_mul hk1 hk1 hk0 zero_le_one
  have ha : 1 ≤ 2 * (1 - (deficitKappa J ^ 2 / 200) / 2) := by
    linarith only [hk2]
  have hscale : 0 ≤ deficitKappa J ^ 2 / 200 := div_nonneg (sq_nonneg _) (by norm_num)
  unfold gaussianD
  refine ⟨div_nonneg hscale (zero_le_one.trans ha), ?_⟩
  calc
    _ ≤ 4 * (deficitKappa J ^ 2 / 200) :=
      mul_le_mul_of_nonneg_left (div_le_self hscale ha) (by norm_num)
    _ = _ := by ring

/-- Multiply the Gaussian bound by |Im s| and use the strip bound on the
term with d. Squaring the entire Gaussian bound would lose summability. -/
theorem mode_im_sq_le {s : ℂ} {κ d : ℝ} (hd : 0 ≤ d)
    (hstrip : |s.im| ≤ 1) (hgauss : |s.im| ≤ 51 * κ + d * ‖s‖ ^ 2) :
    s.im ^ 2 ≤ (51 * κ) ^ 2 + 2 * d * ‖s‖ ^ 2 := by
  have hprod := mul_le_mul_of_nonneg_right hgauss (abs_nonneg s.im)
  have htail := mul_le_mul_of_nonneg_left hstrip (mul_nonneg hd (sq_nonneg ‖s‖))
  have hy := sq_nonneg (51 * κ - |s.im|)
  rw [← sq_abs s.im]
  linear_combination 2 * hprod + 2 * htail + hy

/-- Before substituting the fixed-precision bound on d, both terms already
have a summable weight in the intended application. -/
theorem scalarDeficit_le_of_mode {s : ℂ} {κ d : ℝ} (hs : s ≠ 0) (hd : 0 ≤ d)
    (hstrip : |s.im| ≤ 1) (hgauss : |s.im| ≤ 51 * κ + d * ‖s‖ ^ 2) :
    scalarDeficit s ≤ 5202 * κ ^ 2 * modeWeight s ^ 2 + 4 * d * modeWeight s := by
  have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  rw [scalarDeficit_eq hs]
  calc
    _ ≤ 2 * ((51 * κ) ^ 2 + 2 * d * ‖s‖ ^ 2) / ‖s‖ ^ 4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mode_im_sq_le hd hstrip hgauss) (by norm_num))
        (pow_nonneg (norm_nonneg _) _)
    _ = _ := by
      unfold modeWeight
      field_simp; ring

theorem mode_bound {J : ℕ} {s : ℂ} (hJ : 100000 ≤ J) (hs : s ≠ 0)
    (hstrip : |s.im| ≤ 1)
    (hgauss : |s.im| ≤ 51 * deficitKappa J + gaussianD (deficitKappa J) * ‖s‖ ^ 2) :
    scalarDeficit s ≤ (5202 * modeWeight s ^ 2 + modeWeight s / 50) * deficitKappa J ^ 2 := by
  obtain ⟨hd, hd'⟩ := gaussianD_bounds hJ
  calc
    _ ≤ 5202 * deficitKappa J ^ 2 * modeWeight s ^ 2 +
        4 * gaussianD (deficitKappa J) * modeWeight s :=
      scalarDeficit_le_of_mode hs hd hstrip hgauss
    _ ≤ 5202 * deficitKappa J ^ 2 * modeWeight s ^ 2 +
        (deficitKappa J ^ 2 / 50) * modeWeight s :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hd' (modeWeight_nonneg s))
    _ = _ := by ring

#print axioms gaussianD_bounds
#print axioms mode_im_sq_le
#print axioms scalarDeficit_le_of_mode
#print axioms mode_bound

end HilbertPolya.Spectral
