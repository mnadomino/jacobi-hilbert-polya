import Spectral.OperatorGramCut

set_option autoImplicit false

namespace HilbertPolya.Spectral.OperatorAdjointBands

open Filter Metric spectrum ContinuousLinearMap
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_band {T : H →L[ℂ] H} {r : ℝ} (hr : 0 < r)
    (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    ∃ a b C : ℝ, 0 < a ∧ a < r ∧ r < b ∧ 0 < C ∧
      ∀ k : ℕ, 0 < k →
        (∀ x : H, (star (Contours.outer r T)) x = 0 →
          ‖((star T)^k) x‖ ≤ C * a^k * ‖1 - Contours.outer r T‖ * ‖x‖) ∧
        (∀ x ∈ (star (Contours.outer r T)).toLinearMap.range,
          b^k * ‖x‖ ≤ C * ‖((star T)^k) x‖) := by
  obtain ⟨a,b,M,ha,har,hrb,hM,hn⟩ := Contours.nearby hr h
  let D := Contours.outer r T
  obtain ⟨c,hl,hb⟩ := hn.self_of_nhds
  have hC : 0 < b * M := mul_pos (hr.trans hrb) hM
  have hD : D * D = D := c.project hl hb
  have hDT : Commute T D := Contours.commutes hr h
  refine ⟨a,b,b*M,ha,har,hrb,hC,?_⟩
  intro k hk
  obtain ⟨hsmall, _⟩ := c.estimates hl hb hk
  have hc₁ : Commute (T^k) (1-D) := ((Commute.one_right T).sub_right hDT).pow_left k
  have hupper : ‖T^k * (1-D)‖ ≤ b*M*a^k * ‖1-D‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro x
    let y := (1-D) x
    have hy : D y = 0 := by
      change (D * (1-D)) x = 0
      rw [mul_sub, mul_one, hD, sub_self, zero_apply]
    have hbnd := mul_le_mul_of_nonneg_left ((1-D).le_opNorm x)
      (show 0 ≤ b*M*a^k by positivity)
    exact (hsmall y hy).trans (by simpa only [y, mul_assoc] using hbnd)
  constructor
  · intro x hx
    -- Use the exact adjoint of T^k(1-D); its norm may carry a fixed extra factor.
    have hstar : star (T^k * (1-D)) = (star T)^k * (1-star D) := by
      rw [hc₁.eq, star_mul, star_pow, star_sub, star_one]
    change (star D) x = 0 at hx
    have hx' : (1-star D) x = x := by simp [sub_apply, hx]
    have he : (star (T^k * (1-D))) x = ((star T)^k) x := by
      rw [hstar]
      change ((star T)^k) ((1-star D) x) = _
      rw [hx']
    rw [← he]
    exact ((star (T^k * (1-D))).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (by
        change ‖(T^k * (1-D)).adjoint‖ ≤ _
        exact (adjoint.norm_map (T^k * (1-D))).le.trans hupper) (norm_nonneg _))
  · intro x hx
    let I := Contours.inverseOn b T k
    obtain ⟨_, hi, _, _, hbnd⟩ := c.inverse hl hb hk
    have hstar : star I * (star T)^k = star D := by
      simpa only [star_mul, star_pow] using congrArg star hi
    have hId : star D * star D = star D := by simpa only [star_mul] using congrArg star hD
    have hfix : (star D) x = x := by
      obtain ⟨y, rfl⟩ := hx
      exact DFunLike.congr_fun hId y
    have hnorm := (star I).le_opNorm (((star T)^k) x)
    have heq : (star I) (((star T)^k) x) = x :=
      (DFunLike.congr_fun hstar x).trans hfix
    rw [heq] at hnorm
    change ‖x‖ ≤ ‖I.adjoint‖ * _ at hnorm
    rw [adjoint.norm_map] at hnorm
    have hI := hnorm.trans (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
    have hpk : 0 < b^k := pow_pos (hr.trans hrb) _
    have hmul := mul_le_mul_of_nonneg_left hI hpk.le
    convert hmul using 1
    field_simp

#print axioms adjoint_band
end HilbertPolya.Spectral.OperatorAdjointBands