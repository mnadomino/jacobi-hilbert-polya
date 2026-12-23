import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Numerical trace tails for exterior-product domination, with zero-based indices. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorTraceTail

open Finset Filter
open scoped Topology

/-- The numerical data furnished by the exterior-product inequality. -/
def ExteriorBound (u v : ℕ → ℝ) : Prop :=
  ∀ n, (∏ i ∈ range n, v i) ≤ ∏ i ∈ range n, u i

private theorem prod_le_mean_pow {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    {n : ℕ} (hn : 0 < n) : (∏ i ∈ range n, z i) ≤ (∑ i ∈ range n, z i) ^ n / (n : ℝ)^n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean (range n) (fun _ => 1) z
    (by simp) (by simpa using hnR) (fun i _ => hz i)
  simp only [Real.rpow_one,sum_const,card_range,nsmul_eq_mul,mul_one,one_mul] at h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => hz i) _) h n
  rw [← Real.rpow_natCast _ n,← Real.rpow_mul (prod_nonneg fun i _ => hz i),
    inv_mul_cancel₀ hnR.ne',Real.rpow_one,div_pow] at hp
  exact hp

private theorem factorial_lower (n : ℕ) : ((n : ℝ) / Real.exp 1)^n ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  rw [div_pow,← Real.exp_nat_mul, mul_one,div_le_iff₀ (Real.exp_pos _)]
  exact (div_le_iff₀ (by exact_mod_cast n.factorial_pos)).mp h |>.trans_eq (mul_comm _ _)

/-- The pointwise consequence of the exterior-product bound and descending output. -/
theorem weighted_bound {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : Antitone v) (hex : ExteriorBound u v) (j : ℕ) :
    v j ≤ Real.exp 1 / ((j : ℝ)+1)^2 * (∑ i ∈ range (j+1), ((i : ℝ)+1) * u i) := by
  let n := j+1
  let w : ℕ → ℝ := fun i => ((i : ℝ)+1) * u i
  let W : ℝ := ∑ i ∈ range n, w i
  have hn : 0 < n := Nat.succ_pos j
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hW : 0 ≤ W := sum_nonneg fun i _ => mul_nonneg (by positivity) (hu i)
  have hvp : v j ^ n ≤ ∏ i ∈ range n, u i := by
    refine le_trans ?_ (hex n)
    have he : (∏ _i ∈ range n, v j) = v j ^ n := by rw [prod_const,card_range]
    rw [← he]
    apply Finset.prod_le_prod₀
    · exact fun _ _ => hv j
    · exact fun i hi => hd (by have := mem_range.mp hi; omega)
  have hprod : (∏ i ∈ range n, ((i : ℝ)+1)) = (n.factorial : ℝ) := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial n
  have hp : (v j * ((n : ℝ) / Real.exp 1))^n ≤ (W / n)^n := by
    calc
      _ ≤ (∏ i ∈ range n, u i) * (n.factorial : ℝ) := by
        rw [mul_pow]
        exact mul_le_mul hvp (factorial_lower n) (by positivity)
          (prod_nonneg fun i _ => hu i)
      _ = ∏ i ∈ range n, w i := by rw [← hprod, mul_comm,← prod_mul_distrib]
      _ ≤ _ := by
        rw [div_pow]
        exact prod_le_mean_pow (fun i => mul_nonneg (by positivity) (hu i)) hn
  have hs := le_of_pow_le_pow_left₀ hn.ne' (div_nonneg hW hnR.le) hp
  have hpos : 0 < (n : ℝ) / Real.exp 1 := div_pos hnR (Real.exp_pos _)
  have heq : (W / n) / ((n : ℝ) / Real.exp 1) = Real.exp 1 / (n : ℝ)^2 * W := by
    field_simp
  have hfinal := (le_div_iff₀ hpos).mpr hs
  rwa [heq,show (n:ℝ) = (j:ℝ)+1 by simp [n]] at hfinal

private theorem reciprocal_tail (m L : ℕ) (hm : 0 < m) :
    (∑ j ∈ Ico m L, (1 : ℝ) / ((j : ℝ)+1)^2) ≤ 1 / (m : ℝ) := by
  by_cases h : m ≤ L
  · have hb (j : ℕ) (hj : j ∈ Ico m L) :
        (1 : ℝ) / ((j : ℝ)+1)^2 ≤ 1 / (j : ℝ) - 1 / ((j : ℝ)+1) := by
      have hpos : 0 < (j : ℝ) := by exact_mod_cast hm.trans_le (mem_Ico.mp hj).1
      field_simp
      nlinarith
    refine (sum_le_sum hb).trans ?_
    rw [sum_Ico_eq_sum_range,show (∑ j ∈ range (L-m),
        ((1 : ℝ) / ((m+j : ℕ) : ℝ) - 1 / (((m+j : ℕ) : ℝ)+1))) =
        ∑ j ∈ range (L-m), ((1 : ℝ) / ((m+j : ℕ) : ℝ) -
          1 / ((m+(j+1) : ℕ) : ℝ)) by simp [Nat.cast_add,add_assoc]]
    rw [sum_range_sub']
    simp only [add_zero,Nat.add_sub_of_le h]
    exact sub_le_self _ (by positivity)
  · rw [Ico_eq_empty (by omega)]
    simp

/-- The manuscript estimate on every finite part of the tail. -/
theorem finite_tail {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : Antitone v) (hex : ExteriorBound u v) {m L : ℕ} (hm : 0 < m) (hL : m ≤ L) :
    (∑ j ∈ Ico m L, v j) ≤
      Real.exp 1 / (m : ℝ) * (∑ i ∈ range m, ((i : ℝ)+1) * u i) +
      2 * Real.exp 1 * (∑ i ∈ Ico m L, u i) := by
  let w : ℕ → ℝ := fun i => ((i : ℝ)+1) * u i
  let d : ℕ → ℝ := fun j => 1 / ((j : ℝ)+1)^2
  have w0 (i : ℕ) : 0 ≤ w i := mul_nonneg (by positivity) (hu i)
  have hrow (j : ℕ) (hj : j ∈ Ico m L) :
      v j ≤ Real.exp 1 * ∑ i ∈ range L, if i ≤ j then d j * w i else 0 := by
    have hf : (range L).filter (fun i => i ≤ j) = range (j+1) := by
      ext i
      simp only [mem_filter,mem_range]
      have := (mem_Ico.mp hj).2
      omega
    rw [← sum_filter,hf,← mul_sum]
    convert weighted_bound hu hv hd hex j using 1
    simp only [d,w,div_eq_mul_inv,one_mul,mul_assoc]
  calc
    _ ≤ ∑ j ∈ Ico m L, Real.exp 1 * ∑ i ∈ range L, if i ≤ j then d j * w i else 0 :=
      sum_le_sum hrow
    _ = Real.exp 1 * ∑ i ∈ range L, (∑ j ∈ Ico (max m i) L, d j) * w i := by
      rw [← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      have hf : (Ico m L).filter (fun j => i ≤ j) = Ico (max m i) L := by
        ext j
        simp [mem_Ico,and_assoc]
      rw [← sum_filter,hf,← sum_mul]
    _ ≤ Real.exp 1 * ∑ i ∈ range L, (1 / ((max m i : ℕ) : ℝ)) * w i := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (reciprocal_tail (max m i) L (hm.trans_le (le_max_left _ _))) (w0 i)
    _ ≤ _ := by
      rw [← sum_range_add_sum_Ico _ hL,mul_add]
      apply add_le_add
      · apply le_of_eq
        rw [div_eq_mul_inv,mul_assoc]
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [max_eq_left (Nat.le_of_lt (mem_range.mp hi)),one_div]
      · rw [mul_comm (2 : ℝ),mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        have hi' := (mem_Ico.mp hi).1
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hm.trans_le hi'
        rw [max_eq_right hi']
        unfold w
        have hb : (1 : ℝ) / (i : ℝ) * ((i : ℝ)+1) ≤ 2 := by
          rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by linarith : (0 : ℝ) < i)]
          linarith
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb (hu i)

/-- Uniform smallness of all finite tail sums. For nonnegative summable
sequences this is equivalent to uniform smallness of the infinite tails. -/
def UniformTail {ι : Type*} (f : ι → ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ m : ℕ, ∀ a L, (∑ i ∈ Ico m L, f a i) ≤ ε

private theorem suffix_le {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {l m : ℕ} (hl : l ≤ m) (L : ℕ) :
    (∑ i ∈ Ico m L, f i) ≤ ∑ i ∈ Ico l L, f i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun i hi => mem_Ico.mpr ⟨hl.trans (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩
  · exact fun i _ _ => hf i

private theorem one_tail {f : ℕ → ℝ} (hs : Summable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ L, (∑ i ∈ Ico m L, f i) ≤ ε := by
  obtain ⟨m,hm⟩ := (Metric.tendsto_atTop.mp hs.hasSum.tendsto_sum_nat) (ε/2) (by positivity)
  refine ⟨m,fun L => ?_⟩
  by_cases hL : m ≤ L
  · have h₁ := hm m le_rfl
    have h₂ := hm L hL
    rw [Real.dist_eq] at h₁ h₂
    have he := sum_range_add_sum_Ico f hL
    linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]
  · rw [Ico_eq_empty (by omega),sum_empty]
    exact hε.le

private theorem finitely_many_tails (u : ℕ → ℕ → ℝ) (hu : ∀ n i, 0 ≤ u n i)
    (hs : ∀ n, Summable (u n)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, ∀ n < N, ∀ L, (∑ i ∈ Ico m L, u n i) ≤ ε := by
  induction N with
  | zero => exact ⟨0,fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ N ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨m,hm⟩ := one_tail (hs N) hε
    refine ⟨max l m,fun n hn L => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h | rfl
    · exact (suffix_le (hu n) (le_max_left _ _) L).trans (hl n h L)
    · exact (suffix_le (hu n) (le_max_right _ _) L).trans (hm L)

/-- Rank-approximation inputs from trace-norm convergence. The residual at
rank l dominates the shifted singular values and has arbitrarily small mass. -/
theorem uniform_input_tails (u : ℕ → ℕ → ℝ) (hu : ∀ n i, 0 ≤ u n i)
    (hs : ∀ n, Summable (u n))
    (approx : ∀ ε > 0, ∃ l : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ r : ℕ → ℝ, Summable r ∧ (∀ j, u n (j+l) ≤ r j) ∧ (∑' j, r j) ≤ ε) :
    UniformTail u := by
  intro ε hε
  obtain ⟨l,hl⟩ := approx ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hl
  obtain ⟨m,hm⟩ := finitely_many_tails u hu hs hε N
  refine ⟨max l m,fun n L => ?_⟩
  by_cases hn : n < N
  · exact (suffix_le (hu n) (le_max_right _ _) L).trans (hm n hn L)
  · obtain ⟨r,hr,hdom,hmass⟩ := hN n (by omega)
    refine (suffix_le (hu n) (le_max_left _ _) L).trans ?_
    rw [sum_Ico_eq_sum_range]
    have hpos (j : ℕ) : 0 ≤ r j := (hu n (j+l)).trans (hdom j)
    exact (sum_le_sum (fun j _ => by simpa only [add_comm l j] using hdom j)).trans
      ((hr.sum_le_tsum _ (fun j _ => hpos j)).trans hmass)

/-- The fixed finite-rank approximation of the limit has residual mass
bounded by its approximation tolerance plus the converging trace distance. -/
theorem uniform_input_tails_of_approx_error (u : ℕ → ℕ → ℝ) (hu : ∀ n i, 0 ≤ u n i)
    (hs : ∀ n, Summable (u n)) (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (approx : ∀ ε > 0, ∃ l : ℕ, ∃ r : ℕ → ℕ → ℝ, ∀ n,
      Summable (r n) ∧ (∀ j, u n (j+l) ≤ r n j) ∧ (∑' j, r n j) ≤ ε + err n) :
    UniformTail u := by
  apply uniform_input_tails u hu hs
  intro ε hε
  obtain ⟨l,r,hr⟩ := approx (ε/2) (by positivity)
  refine ⟨l,?_⟩
  filter_upwards [herr.eventually_lt_const (show 0 < ε/2 by positivity)] with n hn
  exact ⟨r n,(hr n).1,(hr n).2.1,(hr n).2.2.trans (by linarith)⟩

/-- Apply the finite estimate uniformly to any family of descending outputs. -/
theorem uniform_output_tails {ι κ : Type*} (u : ι → ℕ → ℝ) (v : ι → κ → ℕ → ℝ)
    (hu : ∀ a i, 0 ≤ u a i) (hv : ∀ a k i, 0 ≤ v a k i)
    (hd : ∀ a k, Antitone (v a k)) (hex : ∀ a k, ExteriorBound (u a) (v a k))
    (hut : UniformTail u) {C : ℝ}
    (hmass : ∀ a l, (∑ i ∈ range l, u a i) ≤ C) :
    UniformTail (fun p : ι × κ => v p.1 p.2) := by
  intro ε hε
  let e := Real.exp 1
  let δ := ε / (6 * e)
  have he : 0 < e := Real.exp_pos _
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδε : 6 * e * δ = ε := by dsimp [δ]; field_simp
  obtain ⟨l,hl⟩ := hut δ hδ
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * e * (l : ℝ) * C / ε)
  let m := max l (N+1)
  have hm : 0 < m := (Nat.succ_pos N).trans_le (le_max_right _ _)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlm : l ≤ m := le_max_left _ _
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast (Nat.le_succ N).trans (le_max_right l (N+1))
  have hsmall : e * (l : ℝ) * C / m ≤ ε / 2 := by
    have h := (div_lt_iff₀ hε).mp (hN.trans_le hNm)
    apply (div_le_iff₀ hmR).mpr
    nlinarith only [h]
  refine ⟨m,fun ⟨a,k⟩ L => ?_⟩
  change (∑ i ∈ Ico m L, v a k i) ≤ ε
  by_cases hL : m ≤ L
  · have hcut : (∑ i ∈ range m, ((i:ℝ)+1)*u a i) ≤ (l:ℝ)*C + (m:ℝ)*δ := by
      rw [← sum_range_add_sum_Ico _ hlm]
      apply add_le_add
      · calc
          _ ≤ ∑ i ∈ range l, (l:ℝ) * u a i := sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast mem_range.mp hi) (hu a i)
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hmass a l) (by positivity)
      · calc
          _ ≤ ∑ i ∈ Ico l m, (m:ℝ) * u a i := sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Ico.mp hi).2) (hu a i)
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hl a m) hmR.le
    have htail := (suffix_le (hu a) hlm L).trans (hl a L)
    refine (finite_tail (hu a) (hv a k) (hd a k) (hex a k) hm hL).trans ?_
    calc
      _ ≤ e / (m:ℝ) * ((l:ℝ)*C + (m:ℝ)*δ) + 2*e*δ :=
        add_le_add (mul_le_mul_of_nonneg_left hcut (by positivity))
          (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = e * (l:ℝ) * C / m + 3*e*δ := by field_simp; ring
      _ ≤ ε := by linarith only [hsmall,hδε]
  · rw [Ico_eq_empty (by omega),sum_empty]
    exact hε.le

private theorem summable_of_tail_bound {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ L ≥ m, (∑ i ∈ Ico m L, f i) ≤ B) : Summable f := by
  apply summable_of_sum_range_le hf (c := (∑ i ∈ range m, f i) + B)
  intro L
  by_cases hm : m ≤ L
  · rw [← sum_range_add_sum_Ico _ hm]
    exact add_le_add le_rfl (h L hm)
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => hf i)).trans (le_add_of_nonneg_right hB)

private theorem tsum_tail_le {f : ℕ → ℝ} (hs : Summable f) {m : ℕ} {B : ℝ}
    (h : ∀ L ≥ m, (∑ i ∈ Ico m L, f i) ≤ B) : (∑' i, f (i+m)) ≤ B := by
  have hshift : Summable (fun i => f (i+m)) :=
    hs.comp_injective (fun _ _ e => Nat.add_right_cancel e)
  apply le_of_tendsto hshift.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun L => ?_
  have hL := h (m+L) (Nat.le_add_right m L)
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at hL
  simpa only [Nat.add_comm] using hL

/-- A family with uniformly small finite tails is summable and has
uniformly small infinite tails. -/
theorem uniform_infinite_tails {ι : Type*} {f : ι → ℕ → ℝ}
    (hf : ∀ a i, 0 ≤ f a i) (ht : UniformTail f) :
    (∀ a, Summable (f a)) ∧ ∀ ε > 0, ∃ m : ℕ, ∀ a, (∑' i, f a (i+m)) ≤ ε := by
  obtain ⟨m₀,hm₀⟩ := ht 1 one_pos
  have hs (a : ι) := summable_of_tail_bound (hf a) zero_le_one (fun L _ => hm₀ a L)
  refine ⟨hs,fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := ht ε hε
  exact ⟨m,fun a => tsum_tail_le (hs a) (fun L _ => hm a L)⟩

/-- The infinite tail estimate (3.1), including summability of the output. -/
theorem trace_tail {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hd : Antitone v) (hex : ExteriorBound u v) (hs : Summable u) {m : ℕ} (hm : 0 < m) :
    Summable v ∧ (∑' j, v (j+m)) ≤
      Real.exp 1 / (m : ℝ) * (∑ i ∈ range m, ((i : ℝ)+1) * u i) +
      2 * Real.exp 1 * (∑' i, u (i+m)) := by
  have hshift : Summable (fun i => u (i+m)) :=
    hs.comp_injective (fun _ _ e => Nat.add_right_cancel e)
  have hB (L : ℕ) (hL : m ≤ L) :
      (∑ j ∈ Ico m L, v j) ≤
        Real.exp 1 / (m : ℝ) * (∑ i ∈ range m, ((i : ℝ)+1) * u i) +
          2 * Real.exp 1 * (∑' i, u (i+m)) := by
    refine (finite_tail hu hv hd hex hm hL).trans (add_le_add le_rfl ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sum_Ico_eq_sum_range]
    simpa only [Nat.add_comm] using
      (hshift.sum_le_tsum (range (L-m)) (fun i _ => hu (i+m)))
  have hvs := summable_of_tail_bound hv
    (by simpa only [Ico_self,sum_empty] using hB m le_rfl) hB
  exact ⟨hvs,tsum_tail_le hvs hB⟩

/-- Uniform output tail bounds pass to a coordinatewise limit through finite sums. -/
theorem limit_tail {ι : Type*} {v : ι → ℕ → ℝ} (ht : UniformTail v)
    (a : ℕ → ι) (b : ℕ → ℝ) (hb : ∀ i, Tendsto (fun n => v (a n) i) atTop (𝓝 (b i))) :
    UniformTail (fun _ : Unit => b) := by
  intro ε hε
  obtain ⟨m,hm⟩ := ht ε hε
  refine ⟨m,fun _ L => ?_⟩
  exact le_of_tendsto (tendsto_finsetSum _ (fun i _ => hb i))
    (Eventually.of_forall fun n => hm (a n) L)

private theorem paired_sum (f : ℕ → ℝ) (m N : ℕ) :
    (∑ i ∈ Ico (2*m) (2*(m+N)), f i) =
      ∑ i ∈ Ico m (m+N), (f (2*i) + f (2*i+1)) := by
  rw [sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,
    show 2*(m+N) - 2*m = 2*N by omega,Nat.add_sub_cancel_left]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = (2*N+1)+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ,ih]
    rw [show 2*m+2*N = 2*(m+N) by omega,
      show 2*m+(2*N+1) = 2*(m+N)+1 by omega,add_assoc]

/-- The difference inequality at indices 2i, with descending difference
values, transfers the two uniform tails to the difference family. -/
theorem difference_tails {ι : Type*} {v : ι → ℕ → ℝ} {b : ℕ → ℝ}
    (hv : UniformTail v) (hb : UniformTail (fun _ : Unit => b))
    (hv0 : ∀ a i, 0 ≤ v a i) (hb0 : ∀ i, 0 ≤ b i)
    (d : ι → ℕ → ℝ) (hd0 : ∀ a i, 0 ≤ d a i) (hdec : ∀ a, Antitone (d a))
    (hpair : ∀ a i, d a (2*i) ≤ v a i + b i) : UniformTail d := by
  intro ε hε
  obtain ⟨l,hl⟩ := hv (ε/4) (by positivity)
  obtain ⟨r,hr⟩ := hb (ε/4) (by positivity)
  let m := max l r
  refine ⟨2*m,fun a L => ?_⟩
  calc
    _ ≤ ∑ i ∈ Ico (2*m) (2*(m+L)), d a i := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hd0 a i)
      intro i hi
      have := mem_Ico.mp hi
      exact mem_Ico.mpr ⟨this.1,by omega⟩
    _ = ∑ i ∈ Ico m (m+L), (d a (2*i) + d a (2*i+1)) := paired_sum _ _ _
    _ ≤ ∑ i ∈ Ico m (m+L), (2 * (v a i + b i)) := sum_le_sum fun i _ => by
      have h := hdec a (Nat.le_succ (2*i))
      linarith only [h,hpair a i]
    _ ≤ ε := by
      rw [← mul_sum,sum_add_distrib]
      have h₁ := (suffix_le (hv0 a) (le_max_left l r) (m+L)).trans (hl a (m+L))
      have h₂ := (suffix_le hb0 (le_max_right l r) (m+L)).trans (hr () (m+L))
      linarith only [h₁,h₂]

/-- Split the numerical trace norm into a fixed finite head and a uniformly
small tail. The head needs only coordinatewise convergence to zero. -/
theorem trace_tendsto_zero {d : ℕ → ℕ → ℝ} (hd0 : ∀ n i, 0 ≤ d n i) (ht : UniformTail d)
    (hl : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 0)) :
    (∀ n, Summable (d n)) ∧ Tendsto (fun n => ∑' i, d n i) atTop (𝓝 0) := by
  obtain ⟨m₀,hm₀⟩ := ht 1 one_pos
  have hs (n : ℕ) := summable_of_tail_bound (hd0 n) zero_le_one (fun L _ => hm₀ n L)
  refine ⟨hs,Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := ht (ε/3) (by positivity)
  have hhead : Tendsto (fun n => ∑ i ∈ range m, d n i) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (range m) (fun i _ => hl i))
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp hhead) (ε/3) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq,sub_zero] at h ⊢
  rw [abs_of_nonneg (tsum_nonneg (hd0 n)),← (hs n).sum_add_tsum_nat_add m]
  have htail := tsum_tail_le (hs n) (fun L _ => hm n L)
  linarith only [(abs_lt.mp h).2,htail,hε]

/-- Two-limit conclusion along k(n) → ∞. The norm-limit inputs are expressed
by finite-coordinate convergence and a two-parameter bound for the difference. -/
theorem two_limit_trace (v d : ℕ → ℕ → ℕ → ℝ) (b : ℕ → ℝ) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (ht : UniformTail (fun p : ℕ × ℕ => v p.1 p.2))
    (hv0 : ∀ n k i, 0 ≤ v n k i) (hb0 : ∀ i, 0 ≤ b i)
    (hd0 : ∀ n k i, 0 ≤ d n k i) (hdec : ∀ n k, Antitone (d n k))
    (hpair : ∀ n k i, d n k (2*i) ≤ v n k i + b i)
    (hcoord : ∀ i, Tendsto (fun n => v n (k n) i) atTop (𝓝 (b i)))
    (hlimit : ∀ ε > 0, ∃ N K : ℕ, ∀ n ≥ N, ∀ k ≥ K, ∀ i, d n k i < ε) :
    (∀ n, Summable (d n (k n))) ∧ Tendsto (fun n => ∑' i, d n (k n) i) atTop (𝓝 0) := by
  have hb := limit_tail ht (fun n => (n,k n)) b hcoord
  have hd := difference_tails ht hb (fun p => hv0 p.1 p.2) hb0
    (fun p => d p.1 p.2) (fun p => hd0 p.1 p.2) (fun p => hdec p.1 p.2)
    (fun p => hpair p.1 p.2)
  apply trace_tendsto_zero (fun n => hd0 n (k n))
  · intro ε hε
    obtain ⟨m,hm⟩ := hd ε hε
    exact ⟨m,fun n L => hm (n,k n) L⟩
  · intro i
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,K,hNK⟩ := hlimit ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hk.eventually (eventually_ge_atTop K))
    refine ⟨max N M,fun n hn => ?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hd0 n (k n) i)]
    exact hNK n ((le_max_left _ _).trans hn) (k n) (hM n ((le_max_right _ _).trans hn)) i

/-- The numerical trace-norm conclusion beginning with the exterior
products of the converging inputs. -/
theorem exterior_two_limit_trace (u : ℕ → ℕ → ℝ) (v d : ℕ → ℕ → ℕ → ℝ)
    (b : ℕ → ℝ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hu : ∀ n i, 0 ≤ u n i) (hs : ∀ n, Summable (u n))
    {C : ℝ} (hmass : ∀ n l, (∑ i ∈ range l, u n i) ≤ C)
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (approx : ∀ ε > 0, ∃ l : ℕ, ∃ r : ℕ → ℕ → ℝ, ∀ n,
      Summable (r n) ∧ (∀ j, u n (j+l) ≤ r n j) ∧ (∑' j, r n j) ≤ ε + err n)
    (hv0 : ∀ n k i, 0 ≤ v n k i) (hvdec : ∀ n k, Antitone (v n k))
    (hex : ∀ n k, ExteriorBound (u n) (v n k)) (hb0 : ∀ i, 0 ≤ b i)
    (hd0 : ∀ n k i, 0 ≤ d n k i) (hdec : ∀ n k, Antitone (d n k))
    (hpair : ∀ n k i, d n k (2*i) ≤ v n k i + b i)
    (hcoord : ∀ i, Tendsto (fun n => v n (k n) i) atTop (𝓝 (b i)))
    (hlimit : ∀ ε > 0, ∃ N K : ℕ, ∀ n ≥ N, ∀ k ≥ K, ∀ i, d n k i < ε) :
    (∀ n, Summable (d n (k n))) ∧ Tendsto (fun n => ∑' i, d n (k n) i) atTop (𝓝 0) := by
  have hi := uniform_input_tails_of_approx_error u hu hs err herr approx
  have hv := uniform_output_tails u v hu hv0 hvdec hex hi hmass
  exact two_limit_trace v d b k hk hv hv0 hb0 hd0 hdec hpair hcoord hlimit

#check trace_tail
#check uniform_infinite_tails
#check limit_tail
#check difference_tails
#check trace_tendsto_zero
#check two_limit_trace
#check exterior_two_limit_trace
#print axioms trace_tail
#print axioms uniform_infinite_tails
#print axioms limit_tail
#print axioms difference_tails
#print axioms trace_tendsto_zero
#print axioms two_limit_trace
#print axioms exterior_two_limit_trace

#check uniform_input_tails
#check uniform_input_tails_of_approx_error
#check uniform_output_tails
#print axioms uniform_input_tails
#print axioms uniform_input_tails_of_approx_error
#print axioms uniform_output_tails

#check weighted_bound
#check finite_tail
#print axioms weighted_bound
#print axioms finite_tail

end HilbertPolya.Spectral.Translation.OperatorTraceTail
