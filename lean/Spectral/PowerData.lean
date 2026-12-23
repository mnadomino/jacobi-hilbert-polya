import Spectral.AllTimes

/-! Prime-power errors in the Gaussian specialization of the trace. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Powers

def ratio := Real.exp (-(Real.log 2)/2)
def major (T : ℝ) (p : ℕ) :=
  (if Real.log p ≤ 4*T then Real.log p / p else 0) + 1 / (p:ℝ)^2
def factor (q J : ℕ) (T y : ℝ) :=
  Real.log q * Real.exp (-y/2 + bandVariance J*T/8)

def forward (q J : ℕ) (T y : ℝ) (p n : ℕ) :=
  Real.log p * Real.exp (-((n:ℝ)+2)*Real.log p) *
    kernel q J T (((n:ℝ)+2)*Real.log p-y)
def backward (q J : ℕ) (T y : ℝ) (p n : ℕ) :=
  Real.log p * kernel q J T (-((n:ℝ)+1)*Real.log p-y)
def correction (q J : ℕ) (T y : ℝ) (p : ℕ) :=
  Real.log p / (p:ℝ)^2 * kernel q J T (Real.log p-y)

theorem ratio_pos : 0 < ratio := Real.exp_pos _
theorem ratio_lt : ratio < 1 := by
  rw [ratio,Real.exp_lt_one_iff]
  linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
theorem major_nonneg (T : ℝ) (p : ℕ) : 0 ≤ major T p := by
  have hn : 0 ≤ Real.log p := by
    by_cases h : p = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
  unfold major
  split <;> positivity

#print axioms ratio_lt
#print axioms major_nonneg
end HilbertPolya.Spectral.PrimeBands.Powers
