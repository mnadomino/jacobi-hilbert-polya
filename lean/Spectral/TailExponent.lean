import Spectral.TruncatedNormal

/-! Detection §6.1. The Gaussian tail factor pays for an inverse square
uniformly in the prime and both translation variables. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Normal
open Filter

private theorem tail_bound {T v R κ z P : ℝ} (hT : 0 ≤ T) (hv : 0 < v)
    (hscale : v = κ ^ 2 / 200 * T) (hR : R = κ * T / 3)
    (hk : 0 < κ) (hk' : κ ≤ 1 / 4) (hP : 0 < P)
    (hlog : Real.log P ≤ T + 2 * κ * T + |z|) :
    Real.exp (-(R ^ 2) / (4 * v)) * shape (2 * v) z ≤
      Real.exp (-T) * (1 / P ^ 2) := by
  have hr : R ^ 2 / (4 * v) = 50 * T / 9 := by
    rw [div_eq_iff (by positivity), hR, hscale]
    ring
  have hs : -(z ^ 2) / (2 * (2 * v)) + 2 * |z| ≤ 4 * v := by
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (|z| - 4 * v), sq_abs z]
  have hv' : v ≤ κ * T := by
    rw [hscale]
    apply mul_le_mul_of_nonneg_right _ hT
    nlinarith only [hk, mul_le_mul_of_nonneg_left hk' hk.le]
  rw [shape, neg_div, hr, one_div, ← Real.exp_log (pow_pos hP 2), ← Real.exp_neg,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
  push_cast
  linarith only [hs, hlog, hv', mul_le_mul_of_nonneg_right hk' hT, hT]

theorem tail_exp {q J : ℕ} (hq : q.Prime) (hJ : 100000 ≤ J) :
    ∀ᶠ l : ℕ in atTop, 1 ≤ variance q J l ∧ 1 ≤ radius q l ∧ 2 ≤ l ∧
      ∀ u ∈ bandDomain q J l, ∀ p : ℕ, p.Prime →
        ∀ y ∈ Set.Icc (0 : ℝ) (Real.log q),
          Real.exp (-(radius q l ^ 2) / (4 * variance q J l)) *
            shape (2 * variance q J l) (Real.log p - bandTime q J l + u - y) ≤
          Real.exp (-(bandTime q J l)) * (1 / (p : ℝ) ^ 2) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hk : deficitKappa J ≤ 1 / 4 := by
    unfold deficitKappa
    rw [div_le_iff₀ (by positivity)]
    linarith [show 100000 ≤ (J : ℝ) by exact_mod_cast hJ]
  have ht : Tendsto (bandTime q J) atTop atTop := bandTime_atTop hq
  have hv : Tendsto (variance q J) atTop atTop := ht.const_mul_atTop (bandVariance_pos J)
  have hr : Tendsto (fun l : ℕ => (l : ℝ) * Real.log q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlog
  filter_upwards [hv.eventually (eventually_ge_atTop 1), hr.eventually (eventually_ge_atTop 3),
    eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop 0)] with l hv₁ hr₁ hl hT
  refine ⟨hv₁, by unfold radius; linarith, hl, ?_⟩
  have he : deficitKappa J * bandTime q J l = l * Real.log q := by
    unfold deficitKappa bandTime bandM
    rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    push_cast
    field_simp
  intro u hu p hp y hy
  refine tail_bound hT (by linarith) rfl (by rw [he, radius]) (kappa_pos J) hk
    (by exact_mod_cast hp.pos) ?_
  have hl' : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
  have hy' : y ≤ deficitKappa J * bandTime q J l := by
    rw [he]
    exact hy.2.trans (le_mul_of_one_le_left hlog.le hl')
  linarith only [hu.1, hy', le_abs_self (Real.log p - bandTime q J l + u - y)]

#check tail_exp
#print axioms tail_exp
end HilbertPolya.Spectral.PrimeBands.Normal
