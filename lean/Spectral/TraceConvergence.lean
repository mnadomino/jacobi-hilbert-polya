import Spectral.WeilDetection

/-! Both grouped prime sums in GaussianIdentity converge at every positive
time. The constant here may depend on time and the translate. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Powers
open Set
variable {q J : ℕ} {T : ℝ}

private theorem decay (hq : q.Prime) (J : ℕ) (hT : 0 < T) (y : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |kernel q J T (x-y)| ≤ C * Real.exp (-3*|x|) := by
  let v := bandVariance J*T
  let P := Real.log q
  let K := 3*(|y|+P)+9*v/2
  have hv : 0 < v := mul_pos (bandVariance_pos J) hT
  have hp : 0 ≤ P := Real.log_nonneg (by exact_mod_cast hq.pos)
  have hs : 0 ≤ Normal.scale v := Real.sqrt_nonneg _
  refine ⟨Real.exp K / Normal.scale v * P,by positivity,fun x => ?_⟩
  have h : ∀ t ∈ uIoc (0:ℝ) P,
      ‖Normal.shape v (x-y-t) / Normal.scale v‖ ≤
        Real.exp K / Normal.scale v * Real.exp (-3*|x|) := by
    rw [uIoc_of_le hp]
    intro t ht
    rw [Real.norm_eq_abs,Normal.shape,abs_of_nonneg (div_nonneg (Real.exp_pos _).le hs),
      div_mul_eq_mul_div,← Real.exp_add]
    apply div_le_div_of_nonneg_right _ hs
    rw [Real.exp_le_exp]
    have hz : |x| ≤ |x-y-t| + |y| + P := by
      have hsum := abs_add_le (x-y-t+y) t
      rw [show x-y-t+y+t=x by ring,abs_of_pos ht.1] at hsum
      linarith [abs_add_le (x-y-t) y,ht.2]
    have htang : -((x-y-t)^2)/(2*v) ≤ -3*|x-y-t| + 9*v/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg (|x-y-t|-3*v),sq_abs (x-y-t)]
    unfold K
    linarith
  rw [mul_right_comm]
  change |∫ t in (0:ℝ)..P, Normal.shape v (x-y-t) / Normal.scale v| ≤ _
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hp] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

theorem trace_summable (hq : q.Prime) (J : ℕ) (hT : 0 < T) (y : ℝ) :
    Summable (first q J T y) ∧ Summable (rest q J T y) := by
  obtain ⟨C,hC,hk⟩ := decay hq J hT y
  have hs := (major_sum hT.le).1
  have one {p : ℕ} (hp : p.Prime) (n : ℕ) {x : ℝ}
      (hx : ((n:ℝ)+1)*Real.log p ≤ |x|) :
      Real.log p * |kernel q J T (x-y)| ≤ C * major T p * ratio^n := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p:ℝ) := by linarith
    have hl := Real.log_nonneg (show 1 ≤ (p:ℝ) by linarith)
    have hn : 0 ≤ (n:ℝ) := by positivity
    have hm : 1 / (p:ℝ)^2 ≤ major T p := by
      unfold major
      apply le_add_of_nonneg_left
      split <;> positivity
    have he : (p:ℝ) * Real.exp (-3*|x|) ≤ 1/(p:ℝ)^2 * ratio^n := by
      calc
        _ = Real.exp (Real.log p + -3*|x|) := by rw [Real.exp_add, Real.exp_log hp0]
        _ ≤ Real.exp (-(2*Real.log p) + (n:ℝ)*(-(Real.log 2)/2)) := by
          rw [Real.exp_le_exp]
          linarith only [hx,mul_nonneg hn hl,mul_le_mul_of_nonneg_left
            (Real.log_le_log (by norm_num) h2) hn]
        _ = _ := by
          rw [Real.exp_add,Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hp0,
            Real.exp_nat_mul,one_div,pow_two,ratio]
    refine (mul_le_mul (Real.log_le_self hp0.le) (hk x) (abs_nonneg _) hp0.le).trans ?_
    rw [mul_left_comm, mul_assoc C]
    exact mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg ratio_pos.le n))) hC
  constructor
  · refine Summable.of_norm_bounded (hs.mul_left C) fun p => ?_
    rw [Real.norm_eq_abs,first]
    split
    · rename_i hp
      have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
      have hl := Real.log_nonneg hp1
      have hm := one hp 0 (x := Real.log p) (by simp [le_abs_self])
      rw [pow_zero,mul_one] at hm
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.log p / p)]
      exact (mul_le_mul_of_nonneg_right (div_le_self hl hp1) (abs_nonneg _)).trans hm
    · rw [abs_zero]
      exact mul_nonneg hC (major_nonneg _ _)
  · suffices h : ∀ p n, |rest q J T y (p,n)| ≤ (2*C)*major T p*ratio^n from
      (joint_bound hs _ h).1
    intro p n
    simp only [rest]
    split
    · rename_i hp
      have hl := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp.pos)
      have ha := one hp n (x := ((n:ℝ)+2)*Real.log p)
        (le_trans (by linarith) (le_abs_self _))
      have hb := one hp n (x := -((n:ℝ)+1)*Real.log p)
        (by rw [neg_mul,abs_neg]; exact le_abs_self _)
      have he : Real.exp (-((n:ℝ)+2)*Real.log p) ≤ 1 := by
        rw [Real.exp_le_one_iff,neg_mul]
        exact neg_nonpos.mpr (by positivity)
      apply (abs_add_le _ _).trans
      rw [forward,backward,abs_mul,abs_mul,abs_mul,abs_of_nonneg hl,abs_of_pos (Real.exp_pos _)]
      have hf := (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl he) (abs_nonneg _)).trans ha
      linarith only [hf,hb]
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (major_nonneg _ _)) (pow_nonneg ratio_pos.le _)

#check trace_summable
#print axioms trace_summable
end HilbertPolya.Spectral.PrimeBands.Powers
