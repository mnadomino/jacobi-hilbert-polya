import Spectral.OperatorGramCut
import Spectral.OperatorStepLimit
import Spectral.OperatorEigenNorm
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open Filter
open scoped Topology BigOperators InnerProductSpace

namespace HilbertPolya.Spectral.OperatorMesh

theorem scalar_error {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    {N : ℕ} (hN : x ≤ (N : ℝ) * δ) (r : ℕ → ℝ)
    (hr : ∀ i : ℕ, (i : ℝ) * δ < r i ∧ r i < ((i : ℝ) + 1) * δ) :
    |x - (∑ i ∈ Finset.range N, if r i < x then δ else 0)| ≤ δ := by
  classical
  let m := ⌊x / δ⌋₊
  have hm : (m : ℝ) ≤ x / δ := Nat.floor_le (div_nonneg hx hδ.le)
  have hm' : x / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmN : m ≤ N := by
    exact_mod_cast hm.trans ((div_le_iff₀ hδ).2 hN)
  have hlo : (m : ℝ) * δ ≤ x := (le_div_iff₀ hδ).1 hm
  have hhi : x < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 hm'
  let S := (Finset.range N).filter (fun i => r i < x)
  have hsub : Finset.range m ⊆ S := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hiR : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi'.trans_le hmN),
      (hr i).2.trans_le ((mul_le_mul_of_nonneg_right hiR hδ.le).trans hlo)⟩
  have hsup : S ⊆ Finset.range (m + 1) := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra! hh
    have hiR : (m : ℝ) + 1 ≤ i := by exact_mod_cast hh
    exact (not_lt_of_ge (hhi.le.trans ((mul_le_mul_of_nonneg_right hiR hδ.le).trans (hr i).1.le)))
      (Finset.mem_filter.mp hi).2
  have hcard : m ≤ S.card ∧ S.card ≤ m + 1 := by
    simpa using And.intro (Finset.card_le_card hsub) (Finset.card_le_card hsup)
  rw [← Finset.sum_filter]
  change |x - ∑ _ ∈ S, δ| ≤ δ
  rw [Finset.sum_const, nsmul_eq_mul, abs_le]
  have hcs : (m : ℝ) ≤ S.card := by exact_mod_cast hcard.1
  have hcs' : (S.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard.2
  constructor
  · have := mul_le_mul_of_nonneg_right hcs' hδ.le
    linarith [add_mul (m : ℝ) 1 δ]
  · have := mul_le_mul_of_nonneg_right hcs hδ.le
    linarith [add_mul (m : ℝ) 1 δ]

#print axioms scalar_error
open PowerRoot OperatorGramCut Metric spectrum ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def steps (P : ℝ → H →L[ℂ] H) (δ : ℝ) (N : ℕ) (r : ℕ → ℝ) :
    H →L[ℂ] H :=
  ∑ i ∈ Finset.range N, (δ : ℂ) • P (r i)

theorem steps_tendsto {ι : Type*} {l : Filter ι} {U : ι → H →L[ℂ] H}
    {T : H →L[ℂ] H} (hc : IsCompactOperator T) (hU : Tendsto U l (𝓝 T))
    {k : ι → ℕ} (hk : Tendsto k l atTop) (δ : ℝ) (N : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j, 0 < r j ∧ sphere (0 : ℂ) (r j) ⊆ resolventSet ℂ T) :
    Tendsto (fun i => steps (fun s => (rightSpace (U i ^ k i) (s ^ k i)).starProjection)
      δ N r) l
      (𝓝 (steps (fun s => (Contours.outer s T).kerᗮ.starProjection) δ N r)) := by
  unfold steps
  exact tendsto_finsetSum _ fun j _ =>
    (rightCut_limit hc (hr j).1 (hr j).2 hU hk).const_smul (δ : ℂ)

theorem powers_limit_of_steps {ι : Type*} {l : Filter ι} [NeBot l]
    {U : ι → H →L[ℂ] H} {T : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hU : Tendsto U l (𝓝 T)) {k : ι → ℕ} (hk : Tendsto k l atTop)
    (δ : ℕ → ℝ) (N : ℕ → ℕ) (r : ℕ → ℕ → ℝ)
    (hr : ∀ n j, 0 < r n j ∧ sphere (0 : ℂ) (r n j) ⊆ resolventSet ℂ T)
    (hδ : Tendsto δ atTop (𝓝 0))
    (ha : ∀ n, ∀ᶠ i in l, ‖Ck (k i) (U i) -
      steps (fun s => (rightSpace (U i ^ k i) (s ^ k i)).starProjection)
        (δ n) (N n) (r n)‖ ≤ δ n) :
    ∃ B, Tendsto (fun n => steps (fun s => (Contours.outer s T).kerᗮ.starProjection)
      (δ n) (N n) (r n)) atTop (𝓝 B) ∧
      Tendsto (fun i => Ck (k i) (U i)) l (𝓝 B) := by
  exact (OperatorStepLimit.step_limit l (fun i => Ck (k i) (U i))
    _ _ δ (fun n => steps_tendsto hc hU hk (δ n) (N n) (r n) (hr n))
    (by simpa only [dist_eq_norm] using ha) hδ).2

#print axioms steps_tendsto
#print axioms powers_limit_of_steps
theorem step_error (S : H →L[ℂ] H) (hc : IsCompactOperator S) {k : ℕ} (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : ‖S‖ ≤ (N : ℝ) * δ)
    (r : ℕ → ℝ) (hr : ∀ j : ℕ, (j : ℝ) * δ < r j ∧ r j < ((j : ℝ) + 1) * δ) :
    ‖Ck k S - steps (fun s => (rightSpace (S ^ k) (s ^ k)).starProjection) δ N r‖ ≤ δ := by
  classical
  let Q := Ck k S
  let c (z : ℂ) : ℂ := if 0 ≤ z.re ∧ z.re ≤ (N : ℝ) * δ then
    ((z.re - ∑ i ∈ Finset.range N, if r i < z.re then δ else 0 : ℝ) : ℂ) else 0
  have hp := Ck_positive k S
  apply OperatorEigenNorm.norm_le Q _ (Ck_compact hk hc) hp.1 hδ.le c
  · intro z
    unfold c
    split
    · rename_i h
      simpa only [Complex.norm_real, Real.norm_eq_abs] using scalar_error hδ h.1 h.2 r hr
    · simpa using hδ.le
  · intro z x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hx' : Q x = z • x := Module.End.mem_eigenspace_iff.mp hx
    have he : Module.End.HasEigenvalue Q.toLinearMap z :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩
    have hzreal : (z.re : ℂ) = z :=
      RCLike.conj_eq_iff_re.mp (hp.1.isSymmetric.conj_eigenvalue_eq_self he)
    have hzn : 0 ≤ z.re := by
      have hh := hp.2 x
      rw [show Ck k S x = z • x from hx', inner_smul_right, inner_self_eq_norm_sq_to_K] at hh
      change 0 ≤ (z * (Complex.ofReal ‖x‖)^2).re at hh
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] at hh
      exact nonneg_of_mul_nonneg_left hh (pow_pos (norm_pos_iff.mpr hx0) 2)
    have hzb : z.re ≤ (N : ℝ) * δ := by
      have hh := Q.le_opNorm x
      rw [hx', norm_smul, ← hzreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzn] at hh
      exact (le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx0)).trans ((norm_Ck_le hk S).trans hN)
    have hr0 (j : ℕ) : 0 ≤ r j :=
      (mul_nonneg (Nat.cast_nonneg j) hδ.le).trans (hr j).1.le
    have hstep : (steps (fun s => (rightSpace (S ^ k) (s ^ k)).starProjection) δ N r) x =
        (↑(∑ j ∈ Finset.range N, if r j < z.re then δ else 0) : ℂ) • x := by
      unfold steps
      simp only [sum_apply, smul_apply,
        Complex.ofReal_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [rightCut_complex_eigen hk (hr0 j) hx']
      split_ifs <;> simp
    rw [sub_apply, show Ck k S x = z • x from hx', hstep]
    simp [c, hzn, hzb, Complex.ofReal_sub, sub_smul, hzreal]

#print axioms step_error

/-- The reference powers and any compact family approaching the same input share one norm limit. -/
theorem powers_limit_of_dense {ι : Type*} {l : Filter ι} [NeBot l]
    {U : ι → H →L[ℂ] H} {T : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hU : Tendsto U l (𝓝 T)) (hUc : ∀ᶠ i in l, IsCompactOperator (U i))
    {k : ι → ℕ} (hk : Tendsto k l atTop)
    (hd : ∀ a b : ℝ, a < b → ∃ r ∈ Set.Ioo a b, sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    ∃ B, Tendsto (fun n : ℕ => Ck (n + 1) T) atTop (𝓝 B) ∧
      Tendsto (fun i => Ck (k i) (U i)) l (𝓝 B) := by
  let R : ℝ := ‖T‖ + 1
  let δ (n : ℕ) : ℝ := R / ((n : ℝ) + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hwidth (n : ℕ) : ((n + 1 : ℕ) : ℝ) * δ n = R := by
    push_cast
    dsimp [δ]
    field_simp
  have hr' (n j : ℕ) : ∃ r ∈ Set.Ioo ((j : ℝ) * δ n) (((j : ℝ) + 1) * δ n),
      sphere (0 : ℂ) r ⊆ resolventSet ℂ T := by
    apply hd
    rw [add_mul, one_mul]
    linarith [hδ n]
  choose r hr hres using hr'
  have hr0 (n j : ℕ) : 0 < r n j :=
    (mul_nonneg (Nat.cast_nonneg j) (hδ n).le).trans_lt (hr n j).1
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  have hkn : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hT : ‖T‖ < R := lt_add_of_pos_right _ zero_lt_one
  have hbound : ∀ᶠ i in l, ‖U i‖ < R := hU.norm.eventually (gt_mem_nhds hT)
  have hka : ∀ᶠ i in l, 0 < k i := hk.eventually (eventually_ge_atTop 1)
  obtain ⟨B, hB, hpow⟩ := powers_limit_of_steps hc hU hk δ (fun n => n + 1) r
    (fun n j => ⟨hr0 n j, hres n j⟩) hδlim (fun n => by
      filter_upwards [hUc, hbound, hka] with i hi hib hik
      exact step_error (U i) hi hik (hδ n) (by rw [hwidth]; exact hib.le) (r n) (hr n))
  obtain ⟨A, hA, href⟩ := powers_limit_of_steps hc tendsto_const_nhds hkn δ (fun n => n + 1) r
    (fun n j => ⟨hr0 n j, hres n j⟩) hδlim (fun n => Eventually.of_forall fun m =>
      step_error T hc (Nat.succ_pos m) (hδ n) (by rw [hwidth]; exact hT.le) (r n) (hr n))
  exact ⟨B, tendsto_nhds_unique hA hB ▸ href, hpow⟩

#print axioms powers_limit_of_dense
end HilbertPolya.Spectral.OperatorMesh
