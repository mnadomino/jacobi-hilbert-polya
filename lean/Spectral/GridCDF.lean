import Spectral.GridData

/-! A compactly supported distribution gives normalized midpoint weights
by taking the mass of one translated period at a time. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands

structure CDF (q l : ℕ) (G : ℝ → ℝ) (L : ℝ) : Prop where
  mono : Monotone G
  lip : ∀ x y, |G x - G y| ≤ L * |x - y|
  left : ∀ x, x < -(l * Real.log q) / 3 → G x = 0
  right : ∀ x, l * Real.log q / 3 < x → G x = 1

def cdfWeight (q : ℕ) (G : ℝ → ℝ) (x : ℝ) := G x - G (x - Real.log q)

variable {q J l : ℕ} {G : ℝ → ℝ} {L : ℝ}

theorem CDF.range (h : CDF q l G L) (x : ℝ) : 0 ≤ G x ∧ G x ≤ 1 := by
  let a := l * Real.log q / 3
  obtain ⟨y, hy⟩ := exists_lt (min x (-a))
  obtain ⟨z, hz⟩ := exists_gt (max x a)
  rw [lt_min_iff] at hy
  rw [max_lt_iff] at hz
  have h₁ := h.mono hy.1.le
  have h₂ := h.mono hz.1.le
  rw [h.left y (by rw [neg_div]; exact hy.2)] at h₁
  rw [h.right z hz.2] at h₂
  exact ⟨h₁, h₂⟩

theorem CDF.profile (h : CDF q l G L) (hq : q.Prime) (hl : 2 ≤ l) :
    Profile q J l (cdfWeight q G) (2 * L) := by
  have hp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hb := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ l by exact_mod_cast hl) hp.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h.lip 1 0)
    exact mul_nonneg (by norm_num) hL
  · intro x
    exact ⟨sub_nonneg.mpr (h.mono (sub_le_self _ hp.le)),
      (sub_le_self _ (h.range _).1).trans (h.range x).2⟩
  · intro x y
    unfold cdfWeight
    rw [sub_sub_sub_comm]
    have ht := h.lip (x - Real.log q) (y - Real.log q)
    rw [sub_sub_sub_cancel_right] at ht
    exact (abs_sub _ _).trans ((add_le_add (h.lip x y) ht).trans_eq
      (by ring))
  · intro x hx
    rw [bandDomain_eq hq, Set.mem_Icc] at hx
    unfold cdfWeight
    rcases not_and_or.mp hx with hx | hx
    · rw [h.left x (by linarith), h.left (x - Real.log q) (by linarith), sub_self]
    · rw [h.right x (by linarith), h.right (x - Real.log q) (by linarith), sub_self]

/-- Reindex the signed shifts by the consecutive differences of a sequence
starting one period before the first shift. -/
theorem sum_cdfWeight_shifts (q l : ℕ) (G : ℝ → ℝ) (x : ℝ) :
    ∑ j ∈ shifts l, cdfWeight q G (x + j * Real.log q) =
      G (x + (l - 1 : ℝ) * Real.log q) - G (x - (l + 1 : ℝ) * Real.log q) := by
  let f (n : ℕ) := G (x + ((n : ℝ) - l - 1) * Real.log q)
  calc
    _ = ∑ n ∈ Finset.range (2 * l), (f (n + 1) - f n) := by
      symm
      refine Finset.sum_bij (fun n _ => (n : ℤ) - l) ?_ ?_ ?_ ?_
      · simp only [Finset.mem_range, shifts, Finset.mem_Ico]
        intros
        omega
      · intros
        omega
      · intro j hj
        simp only [shifts, Finset.mem_Ico] at hj
        exact ⟨(j + l).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _
        unfold f cdfWeight
        push_cast
        congr 2 <;> ring
    _ = f (2 * l) - f 0 := Finset.sum_range_sub f _
    _ = _ := by
      unfold f
      push_cast
      congr 2 <;> ring

theorem CDF.sum_mid (h : CDF q l G L) (hq : q.Prime) (hl : 2 ≤ l)
    (i : Fin (cellCount q J l)) :
    ∑ j ∈ shifts l, cdfWeight q G (mid q J l i j) = 1 := by
  have hp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hb := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ l by exact_mod_cast hl) hp.le
  have hn : 0 < (cellCount q J l : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hm : 0 < mesh q J l := div_pos hp hn
  have hi : (i.val : ℝ) + 1 ≤ cellCount q J l := by exact_mod_cast i.isLt
  have hu := mul_le_mul_of_nonneg_right hi hm.le
  have he : (cellCount q J l : ℝ) * mesh q J l = Real.log q := mul_div_cancel₀ _ hn.ne'
  rw [he] at hu
  have hx : 0 ≤ (i.val + 1/2 : ℝ) * mesh q J l := by positivity
  unfold mid
  rw [sum_cdfWeight_shifts, h.right _ (by linarith), h.left _ (by linarith), sub_zero]

#check CDF.profile
#check CDF.sum_mid
#print axioms CDF.range
#print axioms CDF.profile
#print axioms sum_cdfWeight_shifts
#print axioms CDF.sum_mid
end HilbertPolya.Spectral.PrimeBands
