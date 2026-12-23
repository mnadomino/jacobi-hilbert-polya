import Spectral.OperatorVolumePower
import Spectral.OperatorPrefixProduct
import Spectral.OperatorSingularExtend
import Spectral.OperatorJointTrace

/-! Approximation-number prefix products of positive powers. -/
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.OperatorExterior

open Finset Filter OperatorApproximation OperatorPrefixProduct OperatorVolumePower
  OperatorSingularExtend OperatorMinMax OperatorTraceTail
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An attaining frame for the powered operator converts the determinant
inequality into the corresponding singular-value inequality. -/
theorem prefix_of_attainment (T : H →L[ℂ] H) (m k : ℕ)
    (hframe : 0 < (∏ i : Fin m, singular (T^k) i) →
      ∃ x y : Fin m → H, Orthonormal ℂ x ∧ Orthonormal ℂ y ∧
        (∏ i : Fin m, singular (T^k) i) = ‖OperatorVolume.coefficientDet (T^k) x y‖) :
    (∏ i : Fin m, singular (T^k) i) ≤ (∏ i : Fin m, singular T i)^k :=
  singular_product_le_of_frame
    (pow_nonneg (prod_nonneg (fun i : Fin m => fun _ => singular_nonneg T i)) k)
    hframe (fun x y hx hy => coefficient_pow_le m k T x y hx hy)

/-- The finite-dimensional inequality extends to trace-class operators via
orthogonal zero extension followed by finite-rank approximation. -/
theorem trace_prefix_of_finite (T : H →L[ℂ] H) (hT : Summable (singular T))
    (m k : ℕ) (hk : 0 < k)
    (hfinite : ∀ (U : Submodule ℂ H) [FiniteDimensional ℂ U] (A : U →L[ℂ] U),
      (∏ i : Fin m, singular (A^k) i) ≤ (∏ i : Fin m, singular A i)^k) :
    (∏ i ∈ range m, singular (T^k) i) ≤ (∏ i ∈ range m, singular T i)^k := by
  have happrox (n : ℕ) : ∃ (S : H →L[ℂ] H) (r : ℕ),
      rank S ≤ (r : Cardinal) ∧ dist S T < 1 / ((n : ℝ)+1) := by
    obtain ⟨r,S,hr,hs,he⟩ := finite_rank_trace_approx T hT
      (show 0 < 1 / ((n : ℝ)+1) by positivity)
    exact ⟨S,r,hr,by rw [dist_comm,dist_eq_norm]; exact (norm_le_traceSum _ hs).trans_lt he⟩
  choose S r hr hdist using happrox
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : Tendsto S atTop (𝓝 T) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with n hn
    exact (hdist n).trans (lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hn))
  apply singular_product_pow_of_tendsto hS
  intro n
  obtain ⟨U,hU,A,hA⟩ := exists_finite_compression (S n) (hr n)
  let _ := hU
  let _ : CompleteSpace U := FiniteDimensional.complete ℂ U
  rw [hA, ← PowerRoot.extend_pow U A hk]
  simp_rw [singular_extend, ← Fin.prod_univ_eq_prod_range]
  exact hfinite U A

/-- The pointwise tail estimate for the positive normalized power, using
zero-based indexing for approximation numbers. -/
theorem power_tail_of_prefix (T : H →L[ℂ] H) (hT : Summable (singular T))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hprefix : ∀ l, (∏ i ∈ range l, singular (T^k) i) ≤
      (∏ i ∈ range l, singular T i)^k) :
    Summable (singular (PowerRoot.Ck k T)) ∧
    (∑' j, singular (PowerRoot.Ck k T) (j+m)) ≤
      Real.exp 1 / (m : ℝ) * (∑ i ∈ range m, ((i : ℝ)+1) * singular T i) +
      2 * Real.exp 1 * (∑' j, singular T (j+m)) := by
  exact trace_tail (singular_nonneg T) (singular_nonneg _) (singular_antitone _)
    (exteriorBound_Ck_of T hk (singular_Ck_pow_trace_class T hT hk) hprefix) hT hm

/-- Trace-sum approximation of the input supplies a single tail cutoff for
all input indices and positive normalized powers. -/
theorem uniform_powers_of_prefix (S : ℕ → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hT : Summable (singular T)) (hs : ∀ n, Summable (singular (S n-T)))
    (ht : Tendsto (fun n => traceSum (S n-T)) atTop (𝓝 0))
    (hprefix : ∀ n k, 0 < k → ∀ m,
      (∏ i ∈ range m, singular (S n ^ k) i) ≤ (∏ i ∈ range m, singular (S n) i)^k) :
    UniformTail (fun p : ℕ × ℕ => singular (PowerRoot.Ck (p.2+1) (S p.1))) := by
  obtain ⟨hS,C,hC⟩ := input_trace_bound S T hT hs ht
  refine uniform_output_tails (fun n => singular (S n))
    (fun (n k : ℕ) => singular (PowerRoot.Ck (k+1) (S n)))
    (fun n => singular_nonneg (S n)) (fun _ _ => singular_nonneg _)
    (fun _ _ => singular_antitone _) ?_ (input_uniform_tails S T hT hs ht) (C := C) ?_
  · intro n k
    exact exteriorBound_Ck_of (S n) k.succ_pos
      (singular_Ck_pow_trace_class (S n) (hS n) k.succ_pos)
      (hprefix n (k+1) k.succ_pos)
  · intro n m
    exact ((hS n).sum_le_tsum (range m) (fun i _ => singular_nonneg _ i)).trans (hC n)

#print axioms prefix_of_attainment
#print axioms trace_prefix_of_finite
#print axioms power_tail_of_prefix
#print axioms uniform_powers_of_prefix

end HilbertPolya.Spectral.Translation.OperatorExterior
