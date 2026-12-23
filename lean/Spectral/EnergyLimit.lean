import Spectral.PrimeCells

/-! Detection §6.1. The energy bound after multiplication by the band length
is eventually smaller than any fixed positive multiple of M⁻². -/

set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands

open MeasureTheory Filter

theorem energy_small {q J : ℕ} (hq : q.Prime) (hJ : 100000 ≤ J) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ l : ℕ in atTop, volume.real (bandDomain q J l) *
      ((bandM q J l ^ 4)⁻¹ + volume.real (bandDomain q J l) *
        (4 * bandTime q J l ^ 2 / (bandM q J l ^ 2 * ((q : ℝ)^l)^94))) <
      (c / bandM q J l)^2 := by
  let a := 2 * (J : ℝ) + 100
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hx : Tendsto (fun l : ℕ => l * Real.log q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  have hlim : Tendsto (fun x : ℝ =>
      2 * (x * Real.exp (-(2 * (J : ℝ)) * x)) +
      16 * a ^ 2 * (x ^ 4 * Real.exp (-94 * x))) atTop (nhds 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast, mul_zero, add_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * (J : ℝ))
        (by positivity)).const_mul 2).add
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(4 : ℕ)) 94
          (by norm_num)).const_mul (16 * a ^ 2))
  filter_upwards [(hlim.comp hx).eventually (gt_mem_nhds (pow_pos hc 2))] with l hl
  let x := l * Real.log q
  have hx' : 0 ≤ x := by unfold x; positivity
  have hm : 0 < bandM q J l := by unfold bandM; positivity
  have hv : volume.real (bandDomain q J l) = 2 * x := by
    rw [bandDomain_eq hq, Real.volume_real_Icc_of_le (neg_le_self hx')]
    unfold x
    ring
  have ht : bandTime q J l = a * x := by
    unfold bandTime bandM a x
    rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  have he : Real.exp (-(2 * (J : ℝ)) * x) = (bandM q J l ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← Real.exp_log (pow_pos hm 2)]
    congr 2
    unfold bandM x
    simp only [Real.log_pow]
    push_cast
    ring
  have hb : Real.exp (-94 * x) = (((q : ℝ)^l)^94)⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← Real.exp_log (show 0 < ((q : ℝ)^l)^94 by positivity)]
    unfold x
    simp only [Real.log_pow]
    push_cast
    rfl
  rw [div_pow, lt_div_iff₀ (pow_pos hm 2), hv, ht]
  calc
    _ = 2 * (x * Real.exp (-(2 * (J : ℝ)) * x)) +
        16 * a ^ 2 * (x ^ 4 * Real.exp (-94 * x)) := by
      rw [he, hb]
      field_simp
      ring
    _ < _ := hl

#check energy_small
#print axioms energy_small

end HilbertPolya.Spectral.PrimeBands
