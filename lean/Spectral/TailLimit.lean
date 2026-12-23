import Spectral.TruncatedNormal

/-! Detection §6.1. A uniform exponential tail remains negligible after
integration on the full band and multiplication by M. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal

open MeasureTheory Filter

theorem small_exp {q J : ℕ} (hq : q.Prime) (hJ : 100000 ≤ J) (C : ℝ)
    (f : ℕ → ℝ → ℝ)
    (hf : ∀ᶠ l : ℕ in atTop, AEStronglyMeasurable (f l) (volume.restrict (bandDomain q J l)) ∧
      ∀ u ∈ bandDomain q J l, |f l u| ≤ C * Real.exp (-(bandTime q J l))) :
    Small q J f := by
  intro c hc
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hx : Tendsto (fun l : ℕ => l * Real.log q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hlim : Tendsto (fun x : ℝ => (2 * C) * (x * Real.exp (-((J : ℝ) + 100) * x)))
      atTop (nhds 0) := by
    simpa only [Real.rpow_one, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ((J : ℝ) + 100)
        (by positivity)).const_mul (2 * C)
  filter_upwards [hf, (hlim.comp hx).eventually (gt_mem_nhds hc)] with l hl hlt
  have hb : ∀ᵐ u ∂volume.restrict (bandDomain q J l),
      |f l u| ≤ C * Real.exp (-(bandTime q J l)) :=
    ae_restrict_of_forall_mem measurableSet_Icc hl.2
  have hi : Integrable (fun _ : ℝ => C * Real.exp (-(bandTime q J l)))
      (volume.restrict (bandDomain q J l)) := integrableOn_const measure_Icc_lt_top.ne
  have hfi := hi.mono' hl.1 (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hfi, (integral_mono_ae hfi.abs hi hb).trans ?_⟩
  have hm : 0 < bandM q J l := by unfold bandM; positivity
  have hv : volume.real (bandDomain q J l) = 2 * (l * Real.log q) := by
    rw [bandDomain_eq hq, Real.volume_real_Icc_of_le (neg_le_self (by positivity))]
    ring
  have he : Real.exp (-(bandTime q J l)) * bandM q J l =
      Real.exp (-((J : ℝ) + 100) * (l * Real.log q)) := by
    rw [← Real.exp_log hm, ← Real.exp_add]
    congr 1
    unfold bandTime bandM
    rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    ring
  rw [setIntegral_const, smul_eq_mul, hv, le_div_iff₀ hm]
  calc
    _ = (2 * C) * ((l * Real.log q) * Real.exp (-((J : ℝ) + 100) * (l * Real.log q))) := by
      rw [← he]
      ring
    _ ≤ c := le_of_lt hlt

#check small_exp
#print axioms small_exp

end HilbertPolya.Spectral.PrimeBands.Normal
