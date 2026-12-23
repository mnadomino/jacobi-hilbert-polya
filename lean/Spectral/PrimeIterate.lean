import Spectral.PrimeAverage

/-! Finite descent of eventual bounds with a fixed decrement at each tolerance. -/
set_option autoImplicit false

namespace HilbertPolya.Spectral.PrimeBands.Dilation

theorem iterate_bound (f : ℝ → ℝ) (hu : ∀ x : ℝ, |f x| ≤ 5)
    (hstep : ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 2*r ≤ b →
      (∀ᶠ x : ℝ in Filter.atTop, |f x| ≤ b) →
      (∀ᶠ x : ℝ in Filter.atTop, |f x| ≤ b-c)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c, hc, step⟩ := hstep (ε/2) (by positivity)
  by_contra no_neighborhood
  have threshold {b : ℝ} (hb : ∀ᶠ x : ℝ in Filter.atTop, |f x| ≤ b) :
      2*(ε/2) ≤ b := by
    by_contra! h
    apply no_neighborhood
    filter_upwards [hb] with x hx
    rw [Real.dist_eq, sub_zero]
    linarith
  have iterate (k : ℕ) : ∀ᶠ x : ℝ in Filter.atTop, |f x| ≤ 5-(k : ℝ)*c := by
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, sub_zero] using Filter.Eventually.of_forall hu
    | succ k ih =>
      simpa only [Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub] using
        step _ (threshold ih) ih
  obtain ⟨k, hk⟩ := exists_nat_gt (5/c)
  have hkc := (div_lt_iff₀ hc).mp hk
  linarith [threshold (iterate k)]

#check iterate_bound
#print axioms iterate_bound

end HilbertPolya.Spectral.PrimeBands.Dilation
