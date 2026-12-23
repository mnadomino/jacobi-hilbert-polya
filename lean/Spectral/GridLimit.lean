import Spectral.GridData

/-! Detection §6.1. The midpoint and trimming losses remain negligible
after paying for the full weight bound and multiplying by M. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands

open MeasureTheory Filter

theorem loss_small {q J : ℕ} (hq : q.Prime) (hJ : 100000 ≤ J)
    {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) :
    ∀ᶠ l : ℕ in atTop, (2 * bandTime q J l) * (1 + 2 * bandTime q J l) *
      loss q J l L ≤ c / bandM q J l := by
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  let a := (2 * (J : ℝ) + 100) * Real.log q
  let b := (J : ℝ) * Real.log q
  let K := 2 * a * (1 + 2 * a)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hlim : Tendsto (fun x : ℝ =>
      (K * 2 * L * Real.log q ^ 2 / q) * (x ^ 3 * Real.exp (-(2 * b) * x)) +
      (K * 4 * q) * (x ^ 3 * Real.exp (-(3 * b) * x))) atTop (nhds 0) := by
    simpa only [Real.rpow_natCast, mul_zero, add_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(3 : ℕ)) (2 * b)
        (by positivity)).const_mul (K * 2 * L * Real.log q ^ 2 / q)).add
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(3 : ℕ)) (3 * b)
          (by positivity)).const_mul (K * 4 * q))
  filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hc),
    eventually_ge_atTop 1] with l hl hl1
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast hl1
  have hm : 0 < bandM q J l := by unfold bandM; positivity
  have hn : (cellCount q J l : ℝ) = q * bandM q J l ^ 3 := by
    unfold cellCount bandM
    push_cast
    rfl
  have hv : volume.real (bandDomain q J l) = 2 * (l * Real.log q) := by
    rw [bandDomain_eq hq, Real.volume_real_Icc_of_le (neg_le_self (by positivity))]
    ring
  have ht : bandTime q J l = a * l := by
    unfold bandTime bandM a
    rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  have he (n : ℕ) : Real.exp (-(n * b) * l) = (bandM q J l ^ n)⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← Real.exp_log (pow_pos hm n)]
    congr 2
    unfold bandM b
    simp only [Real.log_pow]
    ring
  have hw : 2 * bandTime q J l * (1 + 2 * bandTime q J l) ≤ K * (l : ℝ)^2 := by
    rw [ht]
    calc
      _ ≤ 2 * (a * l) * (l + 2 * (a * l)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hl' _) (by positivity)
      _ = _ := by unfold K; ring
  have hpos : 0 ≤ loss q J l L := by
    rw [loss, mesh, trim, hv, hn]
    positivity
  rw [le_div_iff₀ hm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hpos) hm.le).trans ?_
  calc
    _ = (K * 2 * L * Real.log q ^ 2 / q) * ((l : ℝ)^3 * Real.exp (-(2 * b) * l)) +
        (K * 4 * q) * ((l : ℝ)^3 * Real.exp (-(3 * b) * l)) := by
      have h₂ := he 2
      have h₃ := he 3
      push_cast at h₂ h₃
      rw [loss, mesh, trim, hv, hn, h₂, h₃]
      field_simp
      ring
    _ ≤ _ := le_of_lt hl

#check loss_small
#print axioms loss_small

end HilbertPolya.Spectral.PrimeBands
