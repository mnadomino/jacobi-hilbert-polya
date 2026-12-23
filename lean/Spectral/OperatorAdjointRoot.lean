import Spectral.OperatorAdjointBands
import Spectral.OperatorRootSplit

set_option autoImplicit false

namespace HilbertPolya.Spectral.OperatorAdjointRoot

open Filter Metric spectrum ContinuousLinearMap Module End
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem rate_le {a b C : ℝ} (ha : 0 ≤ a)
    (h : ∀ k : ℕ, 0 < k → b^k ≤ C * a^k) : b ≤ a := by
  by_contra! hb
  have hb0 : 0 < b := ha.trans_lt hb
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb0.le)
    ((div_lt_one hb0).mpr hb)).const_mul C
  have hle : ∀ᶠ k : ℕ in atTop, 1 ≤ C * (a / b)^k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hb0 _), one_mul]
    exact h k hk
  have ht' : Tendsto (fun k : ℕ => C * (a / b)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht
  have : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht' hle
  norm_num at this

omit [CompleteSpace H] in
private theorem pow_norm_of_eigen (A : H →L[ℂ] H) {z : ℂ} {x : H}
    (hx : A x = z • x) (k : ℕ) : ‖(A^k) x‖ = ‖z‖^k * ‖x‖ := by
  have hpow : ∀ n : ℕ, (A^n) x = (z^n) • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' z]
      change A ((A^n) x) = _
      rw [ih, map_smul, hx, smul_smul, mul_comm]
  rw [hpow, norm_smul, norm_pow]

/-- The adjoint contour splits generalized eigenspaces by modulus. -/
theorem root_sides {T : H →L[ℂ] H} {r : ℝ} (hr : 0 < r)
    (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) (z : ℂ) :
    (r < ‖z‖ → genEigenspace (star T).toLinearMap z ⊤ ≤
        (star (Contours.outer r T)).toLinearMap.range) ∧
      (‖z‖ ≤ r → genEigenspace (star T).toLinearMap z ⊤ ≤
        (star (Contours.outer r T)).toLinearMap.ker) := by
  let P := star (Contours.outer r T)
  have hP : P * P = P := by
    simpa only [P, star_mul] using congrArg star (Contours.idempotent hr h)
  have hc : Commute (star T) P := by
    have hh := congrArg star (Contours.commutes hr h).eq
    change star T * P = P * star T
    simpa only [P, star_mul] using hh.symm
  have hc' : Commute (star T).toLinearMap P.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hc.eq
  have hP' : P.toLinearMap * P.toLinearMap = P.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hP
  obtain ⟨a,b,C,ha,har,hrb,_,hbnd⟩ := OperatorAdjointBands.adjoint_band hr h
  constructor
  · intro hz
    apply OperatorRootSplit.root_projection hc' hP'
    intro x hx he
    by_contra hx0
    have hb : ‖z‖ ≤ a := rate_le ha.le fun k hk => by
      have hh := (hbnd k hk).1 x hx
      rw [pow_norm_of_eigen (star T) he k, mul_right_comm C (a^k)] at hh
      exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx0)
    exact (not_le_of_gt (har.trans hz)) hb
  · intro hz
    apply OperatorRootSplit.root_projection_zero hc'
    intro x hx he
    by_contra hx0
    have hb : b ≤ ‖z‖ := rate_le (norm_nonneg z) fun k hk => by
      have hh := (hbnd k hk).2 x hx
      rw [pow_norm_of_eigen (star T) he k, ← mul_assoc] at hh
      exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx0)
    exact (not_le_of_gt (hz.trans_lt hrb)) hb

#print axioms root_sides
end HilbertPolya.Spectral.OperatorAdjointRoot