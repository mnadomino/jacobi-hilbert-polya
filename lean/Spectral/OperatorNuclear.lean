import Spectral.OperatorSection
open MeasureTheory

/-! Uniform bounds on orthonormal matrix sums of finite-section errors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology InnerProductSpace

namespace HilbertPolya.Spectral.Translation.OperatorNuclear

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι] {x y : ι → V}

theorem one (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) (u v : V) :
    (∑ i, ‖inner ℂ (y i) (rankOne ℂ u v (x i))‖) ≤ ‖u‖ * ‖v‖ := by
  simp only [rankOne_apply, inner_smul_right, norm_mul, norm_inner_symm v]
  rw [mul_comm ‖u‖]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  exact mul_le_mul
    ((Real.sqrt_le_sqrt (hx.sum_inner_products_le v)).trans_eq (Real.sqrt_sq (norm_nonneg _)))
    ((Real.sqrt_le_sqrt (hy.sum_inner_products_le u)).trans_eq (Real.sqrt_sq (norm_nonneg _)))
    (Real.sqrt_nonneg _) (norm_nonneg _)

def cost (P : V →L[ℂ] V) (u v : V) := ‖P u - u‖ * ‖P v‖ + ‖u‖ * ‖P v - v‖

def err (P T : V →L[ℂ] V) := P ∘L T ∘L P - T

theorem err_one (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y)
    (P : V →L[ℂ] V) (hp : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b)) (u v : V) :
    (∑ i, ‖inner ℂ (y i) (err P (rankOne ℂ u v) (x i))‖) ≤ cost P u v := by
  have he : err P (rankOne ℂ u v) =
      rankOne ℂ (P u - u) (P v) + rankOne ℂ u (P v - v) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [err, sub_apply, ContinuousLinearMap.comp_apply,
      add_apply, rankOne_apply, map_smul, inner_sub_left, hp,
      smul_sub, sub_smul]
    abel
  rw [he]
  refine le_trans ?_ (add_le_add (one hx hy (P u - u) (P v)) (one hx hy u (P v - v)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [add_apply, inner_add_right]
  exact norm_add_le _ _

theorem series (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y)
    (P : V →L[ℂ] V) (hp : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b))
    {u v : ℕ → V} {T : V →L[ℂ] V}
    (ht : HasSum (fun n => rankOne ℂ (u n) (v n)) T)
    (hc : Summable (fun n => cost P (u n) (v n))) :
    (∑ i, ‖inner ℂ (y i) (err P T (x i))‖) ≤ ∑' n, cost P (u n) (v n) := by
  have hlim (i : ι) :
      HasSum (fun n => inner ℂ (y i) (err P (rankOne ℂ (u n) (v n)) (x i)))
        (inner ℂ (y i) (err P T (x i))) := by
    exact (((ht.mapL (ContinuousLinearMap.apply ℂ V (P (x i)))).mapL P).sub
      (ht.mapL (ContinuousLinearMap.apply ℂ V (x i)))).mapL (innerSL ℂ (y i))
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ
    (fun i _ => (hlim i).tendsto_sum_nat.norm)) hc.hasSum.tendsto_sum_nat ?_
  filter_upwards with m
  refine le_trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun n _ => err_one hx hy P hp (u n) (v n)

theorem dominated (P : V →L[ℂ] V) (hp : ∀ a, ‖P a‖ ≤ ‖a‖) (u v : V) :
    ‖cost P u v‖ ≤ 4 * (‖u‖ * ‖v‖) := by
  unfold cost
  rw [Real.norm_of_nonneg (by positivity)]
  have h (a : V) := (norm_sub_le (P a) a).trans (add_le_add_left (hp a) ‖a‖)
  calc
    _ ≤ (‖u‖ + ‖u‖) * ‖v‖ + ‖u‖ * (‖v‖ + ‖v‖) :=
      add_le_add (mul_le_mul (h u) (hp v) (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (h v) (norm_nonneg _))
    _ = _ := by ring

theorem compress (P : ℕ → V →L[ℂ] V)
    (hp : ∀ n a b, inner ℂ (P n a) b = inner ℂ a (P n b))
    (hb : ∀ n a, ‖P n a‖ ≤ ‖a‖) (hl : ∀ a, Tendsto (fun n => P n a) atTop (𝓝 a))
    {u v : ℕ → V} {T : V →L[ℂ] V}
    (hu : Summable (fun n => ‖u n‖ * ‖v n‖))
    (ht : HasSum (fun n => rankOne ℂ (u n) (v n)) T) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n, 0 ≤ b n ∧
      ∀ (m : ℕ) (f g : Fin m → V), Orthonormal ℂ f → Orthonormal ℂ g →
      (∑ i, ‖inner ℂ (g i) (err (P n) T (f i))‖) ≤ b n := by
  refine ⟨fun n => ∑' j, cost (P n) (u j) (v j), ?_, ?_⟩
  · have he (j : ℕ) : Tendsto (fun n => cost (P n) (u j) (v j)) atTop (𝓝 0) := by
      simpa only [cost, sub_self, norm_zero, zero_mul, mul_zero, add_zero] using
        ((((hl (u j)).sub_const (u j)).norm.mul (hl (v j)).norm).add
          ((((hl (v j)).sub_const (v j)).norm).const_mul ‖u j‖))
    have h := tendsto_integral_of_dominated_convergence (μ := Measure.count)
      (F := fun n j => cost (P n) (u j) (v j)) (f := fun _ => 0)
      (fun j => 4 * (‖u j‖ * ‖v j‖))
      (fun _ => (measurable_of_countable _).aestronglyMeasurable)
      (integrable_count_iff.mpr (hu.mul_left 4).norm)
      (fun n => ae_of_all _ fun j => dominated _ (hb n) _ _)
      (ae_of_all _ he)
    have hi (n : ℕ) : Integrable (fun j => cost (P n) (u j) (v j)) Measure.count :=
      integrable_count_iff.mpr ((hu.mul_left 4).of_norm_bounded
        (fun j => dominated (P n) (hb n) (u j) (v j))).norm
    simp_rw [integral_countable (hi _), Measure.real, Measure.count_singleton,
      ENNReal.toReal_one, one_smul, integral_zero] at h
    exact h
  · intro n
    refine ⟨tsum_nonneg (fun i => by unfold cost; positivity), ?_⟩
    intro m f g hf hg
    exact series hf hg (P n) (hp n) ht
      ((hu.mul_left 4).of_norm_bounded fun j => dominated _ (hb n) _ _)
theorem full (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y)
    {u v : ℕ → V} {T : V →L[ℂ] V}
    (hu : Summable (fun n => ‖u n‖ * ‖v n‖))
    (ht : HasSum (fun n => rankOne ℂ (u n) (v n)) T) :
    (∑ i, ‖inner ℂ (y i) (T (x i))‖) ≤ ∑' n, ‖u n‖ * ‖v n‖ := by
  have hc : Summable (fun n => cost 0 (u n) (v n)) := by simpa [cost] using hu
  simpa [err, cost] using series hx hy 0 (by simp) ht hc

#check full
#print axioms full
end

open OperatorSection

theorem arithmetic (S : ℕ → Submodule ℂ E) [∀ n, FiniteDimensional ℂ (S n)]
    (hl : ∀ a, Tendsto (fun n => (S n).starProjection a) atTop (𝓝 a)) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n, 0 ≤ b n ∧
      ∀ (m : ℕ) (f g : Fin m → E), Orthonormal ℂ f → Orthonormal ℂ g →
      (∑ i, ‖inner ℂ (g i) (err (S n).starProjection B (f i))‖) ≤ b n := by
  obtain ⟨u,v,hu,ht⟩ := nuclear
  exact compress (fun n => (S n).starProjection)
    (fun n => (S n).inner_starProjection_left_eq_right)
    (fun n => (S n).norm_starProjection_apply_le) hl hu ht

#check one
#print axioms one
#check err_one
#print axioms err_one
#check series
#print axioms series
#check dominated
#print axioms dominated
#check compress
#print axioms compress
#check arithmetic
#print axioms arithmetic
end HilbertPolya.Spectral.Translation.OperatorNuclear
