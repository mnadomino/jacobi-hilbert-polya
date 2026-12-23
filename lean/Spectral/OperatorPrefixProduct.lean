import Spectral.OperatorVolume
import Spectral.OperatorPowerRoot

/-! Remove the iterative power from a prefix-product comparison. -/
set_option autoImplicit false

namespace HilbertPolya.Spectral.Translation.OperatorPrefixProduct

open Finset Filter OperatorTraceTail OperatorApproximation OperatorVolume
open scoped Topology

/-- The normalized output comparison follows from the unnormalized
prefix inequality and the coordinatewise power identity. -/
theorem exteriorBound_of_power {u v w : ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hpow : ∀ i, v i ^ k = w i)
    (hprefix : ∀ m, (∏ i ∈ range m, w i) ≤ (∏ i ∈ range m, u i) ^ k) :
    ExteriorBound u v := by
  intro m
  apply (pow_le_pow_iff_left₀ (prod_nonneg fun i _ => hv i)
    (prod_nonneg fun i _ => hu i) (Nat.ne_of_gt hk)).mp
  rw [← Finset.prod_pow]
  simpa only [hpow] using hprefix m

/-- The same cutoff works for every positive iterative power. -/
theorem uniform_output_tails_of_power {ι : Type*} (u : ι → ℕ → ℝ)
    (v w : ι → {k : ℕ // 0 < k} → ℕ → ℝ)
    (hu : ∀ a i, 0 ≤ u a i) (hv : ∀ a k i, 0 ≤ v a k i)
    (hdec : ∀ a k, Antitone (v a k))
    (hpow : ∀ a k i, v a k i ^ k.val = w a k i)
    (hprefix : ∀ a k m, (∏ i ∈ range m, w a k i) ≤ (∏ i ∈ range m, u a i) ^ k.val)
    (hut : UniformTail u) {C : ℝ}
    (hmass : ∀ a l, (∑ i ∈ range l, u a i) ≤ C) :
    UniformTail (fun p : ι × {k : ℕ // 0 < k} => v p.1 p.2) :=
  uniform_output_tails u v hu hv hdec
    (fun a k => exteriorBound_of_power k.prop (hu a) (hv a k) (hpow a k) (hprefix a k))
    hut hmass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Operator form of the bridge. The approximation-number identity for
the root and arbitrary-prefix inequality for ordinary powers are explicit. -/
theorem exteriorBound_Ck_of [CompleteSpace H] (T : H →L[ℂ] H) {k : ℕ} (hk : 0 < k)
    (hroot : ∀ i, singular (PowerRoot.Ck k T) i ^ k = singular (T^k) i)
    (hprefix : ∀ m, (∏ i ∈ range m, singular (T^k) i) ≤
      (∏ i ∈ range m, singular T i) ^ k) :
    ExteriorBound (singular T) (singular (PowerRoot.Ck k T)) :=
  exteriorBound_of_power hk (singular_nonneg T) (singular_nonneg _) hroot hprefix

/-- An arbitrary-prefix bound for approximating operators passes to an
operator-norm limit for each power. -/
theorem singular_product_pow_of_tendsto {S : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hS : Tendsto S atTop (𝓝 T)) (m k : ℕ)
    (hprefix : ∀ n, (∏ i ∈ range m, singular (S n ^ k) i) ≤
      (∏ i ∈ range m, singular (S n) i) ^ k) :
    (∏ i ∈ range m, singular (T^k) i) ≤ (∏ i ∈ range m, singular T i) ^ k := by
  have coord {A : ℕ → H →L[ℂ] H} {B : H →L[ℂ] H} (hA : Tendsto A atTop (𝓝 B))
      (i : ℕ) : Tendsto (fun n => singular (A n) i) atTop (𝓝 (singular B i)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hA ε hε] with n hn
    rw [Real.dist_eq]
    exact (singular_dist_le_norm (A n) B i).trans_lt (by simpa [dist_eq_norm] using hn)
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetProd _ (fun i _ => coord (hS.pow k) i))
    ((tendsto_finsetProd _ (fun i _ => coord hS i)).pow k)
    (Eventually.of_forall hprefix)

/-- To turn coefficient determinant bounds into a singular-product bound,
it suffices to exhibit an attaining pair of orthonormal frames when the
prefix product is positive. The zero-prefix case needs no frame at all. -/
theorem singular_product_le_of_frame {T : H →L[ℂ] H} {m : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (hframe : 0 < (∏ i : Fin m, singular T i) →
      ∃ x y : Fin m → H, Orthonormal ℂ x ∧ Orthonormal ℂ y ∧
        (∏ i : Fin m, singular T i) = ‖coefficientDet T x y‖)
    (hcoeff : ∀ x y : Fin m → H, Orthonormal ℂ x → Orthonormal ℂ y →
      ‖coefficientDet T x y‖ ≤ B) :
    (∏ i : Fin m, singular T i) ≤ B := by
  by_cases hp : 0 < (∏ i : Fin m, singular T i)
  · obtain ⟨x, y, hx, hy, he⟩ := hframe hp
    exact he.le.trans (hcoeff x y hx hy)
  · exact (le_of_not_gt hp).trans hB

/-- The positive prefix is attained if its approximation numbers, squared,
are represented by an orthonormal Gram eigenframe with multiplicities. -/
theorem coefficient_eq_prefix_of_gram_frame [CompleteSpace H] (T : H →L[ℂ] H)
    {m : ℕ} (x : Fin m → H) (hx : Orthonormal ℂ x)
    (hpos : ∀ i : Fin m, 0 < singular T i)
    (he : ∀ i : Fin m, T.adjoint (T (x i)) =
      ((singular T i : ℂ)^2) • x i) :
    ∃ y : Fin m → H, Orthonormal ℂ y ∧
      ‖coefficientDet T x y‖ = ∏ i : Fin m, singular T i := by
  let s : Fin m → ℂ := fun i => singular T i
  have hs (i : Fin m) : s i ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos i).ne'
  have hconj (i : Fin m) : (starRingEnd ℂ) (s i) = s i := Complex.conj_ofReal _
  let y : Fin m → H := fun i => (s i)⁻¹ • T (x i)
  have hTy (i j : Fin m) :
      inner ℂ (T (x i)) (T (x j)) = s j ^ 2 * (if i = j then 1 else 0) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, he, inner_smul_right,
      orthonormal_iff_ite.mp hx]
  have hy : Orthonormal ℂ y := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [y, inner_smul_left, inner_smul_right, map_inv₀, hconj, hTy]
    split_ifs with h
    · subst j
      field_simp [hs]
    · simp
  refine ⟨y, hy, ?_⟩
  have hd : Matrix.of (fun i j => inner ℂ (y i) (T (x j))) = Matrix.diagonal s := by
    ext i j
    simp only [Matrix.of_apply, y, inner_smul_left, map_inv₀, hconj, hTy, Matrix.diagonal_apply]
    split_ifs with h
    · subst j
      field_simp [hs]
    · simp
  rw [coefficientDet, hd, Matrix.det_diagonal, norm_prod]
  exact prod_congr rfl (fun i _ => Complex.norm_of_nonneg (hpos i).le)

#check exteriorBound_of_power
#check uniform_output_tails_of_power
#check exteriorBound_Ck_of
#check singular_product_pow_of_tendsto
#check singular_product_le_of_frame
#check coefficient_eq_prefix_of_gram_frame
#print axioms exteriorBound_of_power
#print axioms uniform_output_tails_of_power
#print axioms exteriorBound_Ck_of
#print axioms singular_product_pow_of_tendsto
#print axioms singular_product_le_of_frame
#print axioms coefficient_eq_prefix_of_gram_frame

end HilbertPolya.Spectral.Translation.OperatorPrefixProduct
