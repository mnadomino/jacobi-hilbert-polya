import Spectral.OperatorTraceTail
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! Approximation numbers and trace tails for bounded complex operators. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorApproximation

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Use cardinal rank so an infinite-rank map cannot pass a finite rank bound. -/
abbrev rank (H : E →L[ℂ] F) : Cardinal := H.toLinearMap.rank

private theorem rank_zero : rank (0 : E →L[ℂ] F) = 0 :=
  LinearMap.rank_zero

private def errors (T : E →L[ℂ] F) (n : ℕ) : Set ℝ :=
  {r | ∃ H : E →L[ℂ] F, rank H ≤ (n : Cardinal) ∧ r = ‖T-H‖}

/-- Zero-based approximation number. At index n the approximating maps
have rank at most n, so index zero gives the operator norm. -/
def singular (T : E →L[ℂ] F) (n : ℕ) : ℝ := sInf (errors T n)

private theorem errors_nonempty (T : E →L[ℂ] F) (n : ℕ) : (errors T n).Nonempty :=
  ⟨_,0,rank_zero.trans_le zero_le,rfl⟩

private theorem errors_bddBelow (T : E →L[ℂ] F) (n : ℕ) : BddBelow (errors T n) :=
  ⟨0,fun _ ⟨H,_,e⟩ => e ▸ norm_nonneg (T-H)⟩

theorem singular_nonneg (T : E →L[ℂ] F) (n : ℕ) : 0 ≤ singular T n :=
  le_csInf (errors_nonempty T n) (fun _ ⟨H,_,e⟩ => e ▸ norm_nonneg (T-H))

theorem singular_le_error (T H : E →L[ℂ] F) {n : ℕ} (hH : rank H ≤ (n : Cardinal)) :
    singular T n ≤ ‖T-H‖ :=
  csInf_le (errors_bddBelow T n) ⟨H,hH,rfl⟩

theorem exists_approx (T : E →L[ℂ] F) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : E →L[ℂ] F, rank H ≤ (n : Cardinal) ∧ ‖T-H‖ < singular T n + ε := by
  obtain ⟨r,⟨H,hH,rfl⟩,hr⟩ :=
    exists_lt_of_csInf_lt (errors_nonempty T n) (lt_add_of_pos_right (singular T n) hε)
  exact ⟨H,hH,hr⟩

theorem singular_antitone (T : E →L[ℂ] F) : Antitone (singular T) := by
  intro i j hij
  apply le_csInf (errors_nonempty T i)
  rintro _ ⟨H,hH,rfl⟩
  exact singular_le_error T H (hH.trans (by exact_mod_cast hij))

theorem singular_le_norm (T : E →L[ℂ] F) (n : ℕ) : singular T n ≤ ‖T‖ := by
  simpa using singular_le_error T 0 (n := n) (rank_zero.trans_le zero_le)

@[simp] theorem singular_zero_index (T : E →L[ℂ] F) : singular T 0 = ‖T‖ := by
  apply le_antisymm (singular_le_norm T 0)
  apply le_csInf (errors_nonempty T 0)
  rintro _ ⟨H,hH,rfl⟩
  have hrs : Module.rank ℂ H.toLinearMap.range = 0 := by simpa using hH
  have he : H = 0 := ContinuousLinearMap.ext fun x =>
    LinearMap.congr_fun (LinearMap.range_eq_bot.mp (Submodule.rank_eq_zero.mp hrs)) x
  rw [he,sub_zero]

theorem singular_eq_zero_of_rank (T : E →L[ℂ] F) {n : ℕ} (hT : rank T ≤ (n : Cardinal)) :
    singular T n = 0 := by
  apply le_antisymm _ (singular_nonneg T n)
  simpa using singular_le_error T T hT

theorem singular_add (S T : E →L[ℂ] F) (i j : ℕ) :
    singular (S+T) (i+j) ≤ singular S i + singular T j := by
  by_contra! h
  let ε := (singular (S+T) (i+j) - (singular S i + singular T j)) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨P,hP,hS⟩ := exists_approx S i (ε := ε/2) (by positivity)
  obtain ⟨Q,hQ,hT⟩ := exists_approx T j (ε := ε/2) (by positivity)
  have hPQ : rank (P+Q) ≤ ((i+j : ℕ) : Cardinal) := by
    change (P.toLinearMap + Q.toLinearMap).rank ≤ _
    exact (LinearMap.rank_add_le P.toLinearMap Q.toLinearMap).trans
      (by rw [Nat.cast_add]; exact add_le_add hP hQ)
  have hb := singular_le_error (S+T) (P+Q) hPQ
  rw [show S+T-(P+Q) = (S-P)+(T-Q) by abel] at hb
  have hh := hb.trans (norm_add_le (S-P) (T-Q))
  dsimp [ε] at hS hT
  linarith only [h,hS,hT,hh]

@[simp] theorem singular_neg (T : E →L[ℂ] F) (n : ℕ) : singular (-T) n = singular T n := by
  have h (S : E →L[ℂ] F) : singular (-S) n ≤ singular S n := by
    apply le_csInf (errors_nonempty S n)
    rintro _ ⟨H,hH,rfl⟩
    have he : rank (-H) ≤ (n : Cardinal) := by
      change Module.rank ℂ (-H.toLinearMap).range ≤ _
      rw [LinearMap.range_neg H.toLinearMap]
      exact hH
    have e := singular_le_error (-S) (-H) he
    rw [show -S - -H = -(S-H) by abel,norm_neg] at e
    exact e
  exact le_antisymm (h T) (by simpa only [neg_neg] using h (-T))

/-- A rank-l summand shifts the approximation-number bound by l. -/
theorem rank_shift (T H : E →L[ℂ] F) {l : ℕ} (hH : rank H ≤ (l : Cardinal)) (i : ℕ) :
    singular T (i+l) ≤ singular (T-H) i := by
  simpa [singular_eq_zero_of_rank H hH,sub_add_cancel] using singular_add (T-H) H i l

/-- This is the zero-based version of the manuscript's 2j-1 bound. -/
theorem difference_two (V W : E →L[ℂ] F) (i : ℕ) :
    singular (V-W) (2*i) ≤ singular V i + singular W i := by
  simpa only [two_mul,sub_eq_add_neg,singular_neg] using singular_add V (-W) i i

theorem singular_dist_le_norm (S T : E →L[ℂ] F) (n : ℕ) :
    |singular S n - singular T n| ≤ ‖S-T‖ := by
  have h (S T : E →L[ℂ] F) : singular S n ≤ singular T n + ‖S-T‖ := by
    simpa [singular_zero_index,sub_add_cancel,add_comm T (S-T),add_comm ‖S-T‖] using
      singular_add T (S-T) n 0
  rw [abs_le]
  have h₁ := h S T
  have h₂ := h T S
  rw [norm_sub_rev] at h₂
  constructor <;> linarith only [h₁,h₂]

/-- The sum of approximation numbers. Statements using it as a trace
norm carry summability of the corresponding sequence. -/
def traceSum (T : E →L[ℂ] F) : ℝ := ∑' i, singular T i

theorem traceSum_nonneg (T : E →L[ℂ] F) : 0 ≤ traceSum T :=
  tsum_nonneg (singular_nonneg T)

theorem norm_le_traceSum (T : E →L[ℂ] F) (hT : Summable (singular T)) : ‖T‖ ≤ traceSum T := by
  rw [← singular_zero_index]
  exact hT.le_tsum 0 (fun i _ => singular_nonneg T i)

open OperatorTraceTail

theorem constant_uniform_tail (T : E →L[ℂ] F) (hT : Summable (singular T)) :
    UniformTail (fun _ : Unit => singular T) := by
  intro ε hε
  obtain ⟨m,hm⟩ := (Metric.tendsto_atTop.mp hT.hasSum.tendsto_sum_nat) (ε/2) (by positivity)
  refine ⟨m,fun _ L => ?_⟩
  by_cases hL : m ≤ L
  · have h₁ := hm m le_rfl
    have h₂ := hm L hL
    rw [Real.dist_eq] at h₁ h₂
    have he := Finset.sum_range_add_sum_Ico (singular T) hL
    linarith only [he,(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]
  · rw [Finset.Ico_eq_empty (by omega),Finset.sum_empty]
    exact hε.le

/-- Trace-sum convergence controls all input tails. The rank-sum
inequality splits the tail between the limit and the differences. -/
theorem input_uniform_tails (S : ℕ → E →L[ℂ] F) (T : E →L[ℂ] F)
    (hT : Summable (singular T)) (hS : ∀ n, Summable (singular (S n-T)))
    (ht : Tendsto (fun n => traceSum (S n-T)) atTop (𝓝 0)) :
    UniformTail (fun n => singular (S n)) := by
  have herror : UniformTail (fun n => singular (S n-T)) := by
    apply uniform_input_tails _ (fun n => singular_nonneg (S n-T)) hS
    intro ε hε
    refine ⟨0,?_⟩
    filter_upwards [ht.eventually_lt_const hε] with n hn
    exact ⟨singular (S n-T),hS n,by simp,hn.le⟩
  apply difference_tails herror (constant_uniform_tail T hT)
    (fun n => singular_nonneg (S n-T)) (singular_nonneg T) _
    (fun n => singular_nonneg (S n)) (fun n => singular_antitone (S n))
  intro n i
  simpa only [two_mul,sub_add_cancel] using singular_add (S n-T) T i i

theorem input_trace_bound (S : ℕ → E →L[ℂ] F) (T : E →L[ℂ] F)
    (hT : Summable (singular T)) (hS : ∀ n, Summable (singular (S n-T)))
    (ht : Tendsto (fun n => traceSum (S n-T)) atTop (𝓝 0)) :
    (∀ n, Summable (singular (S n))) ∧ ∃ C : ℝ, ∀ n, traceSum (S n) ≤ C := by
  have htail := input_uniform_tails S T hT hS ht
  obtain ⟨hs,ht'⟩ := uniform_infinite_tails (fun n => singular_nonneg (S n)) htail
  obtain ⟨m,hm⟩ := ht' 1 one_pos
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  have hn (n : ℕ) : ‖S n‖ ≤ ‖T‖+C := by
    have hC' := hC (traceSum (S n-T)) ⟨n,rfl⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (traceSum_nonneg _)] at hC'
    calc
      ‖S n‖ = ‖T+(S n-T)‖ := by rw [add_comm,sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add le_rfl ((norm_le_traceSum (S n-T) (hS n)).trans hC'))
  refine ⟨hs, (m:ℝ)*(‖T‖+C)+1,fun n => ?_⟩
  change (∑' i, singular (S n) i) ≤ _
  rw [← (hs n).sum_add_tsum_nat_add m]
  apply add_le_add _ (hm n)
  calc
    _ ≤ ∑ _i ∈ Finset.range m, (‖T‖+C) := Finset.sum_le_sum fun i _ =>
      (singular_le_norm (S n) i).trans (hn n)
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Operator-to-numerical bridge. The exterior bound remains an explicit
premise on the operators V(n,k). The joint norm limit supplies both of
the numerical limit premises. -/
theorem power_trace_convergence (S : ℕ → E →L[ℂ] F) (T B : E →L[ℂ] F)
    (V : ℕ → ℕ → E →L[ℂ] F) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hT : Summable (singular T)) (hS : ∀ n, Summable (singular (S n-T)))
    (ht : Tendsto (fun n => traceSum (S n-T)) atTop (𝓝 0))
    (hex : ∀ n j, ExteriorBound (singular (S n)) (singular (V n j)))
    (hV : ∀ ε > 0, ∃ N K : ℕ, ∀ n ≥ N, ∀ j ≥ K, ‖V n j-B‖ < ε) :
    (∀ n, Summable (singular (V n (k n)-B))) ∧
      Tendsto (fun n => traceSum (V n (k n)-B)) atTop (𝓝 0) := by
  have hi := input_uniform_tails S T hT hS ht
  obtain ⟨hs,C,hC⟩ := input_trace_bound S T hT hS ht
  have ho := uniform_output_tails (fun n => singular (S n)) (fun n j => singular (V n j))
    (fun n => singular_nonneg (S n)) (fun n j => singular_nonneg (V n j))
    (fun n j => singular_antitone (V n j)) hex hi
    (fun n l => ((hs n).sum_le_tsum (Finset.range l) (fun i _ => singular_nonneg (S n) i)).trans (hC n))
  refine two_limit_trace (fun n j => singular (V n j)) (fun n j => singular (V n j-B))
    (singular B) k hk ho (fun n j => singular_nonneg (V n j)) (singular_nonneg B)
    (fun n j => singular_nonneg (V n j-B)) (fun n j => singular_antitone (V n j-B))
    (fun n j => difference_two (V n j) B) ?_ ?_
  · intro i
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,K,hNK⟩ := hV ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hk.eventually (eventually_ge_atTop K))
    refine ⟨max N M,fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (singular_dist_le_norm (V n (k n)) B i).trans_lt
      (hNK n ((le_max_left _ _).trans hn) (k n) (hM n ((le_max_right _ _).trans hn)))
  · intro ε hε
    obtain ⟨N,K,hNK⟩ := hV ε hε
    exact ⟨N,K,fun n hn j hj i => (singular_le_norm (V n j-B) i).trans_lt (hNK n hn j hj)⟩

#check constant_uniform_tail
#check input_uniform_tails
#check input_trace_bound
#check power_trace_convergence
#print axioms constant_uniform_tail
#print axioms input_uniform_tails
#print axioms input_trace_bound
#print axioms power_trace_convergence

#check singular_nonneg
#check singular_antitone
#check singular_le_norm
#check singular_zero_index
#check singular_add
#check rank_shift
#check difference_two
#check singular_dist_le_norm
#print axioms singular_nonneg
#print axioms singular_antitone
#print axioms singular_le_norm
#print axioms singular_zero_index
#print axioms singular_add
#print axioms rank_shift
#print axioms difference_two
#print axioms singular_dist_le_norm

end HilbertPolya.Spectral.Translation.OperatorApproximation
