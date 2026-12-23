import Spectral.PowerData

/-! Three exponential bounds at the original Gaussian variance. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Powers
open Set Filter

variable {q J : ℕ} {T y : ℝ}

private theorem tangent {v : ℝ} (hv : 0 < v) (a z : ℝ) :
    -(z^2)/(2*v) ≤ a*z + a^2*v/2 := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (z + a*v)]

structure Bounds (q J : ℕ) (T y : ℝ) : Prop where
  near : ∀ x : ℝ, |kernel q J T (x-y)| ≤ factor q J T y * Real.exp (x/2)
  far : ∀ x : ℝ, 4*T ≤ x → |kernel q J T (x-y)| ≤ factor q J T y * Real.exp (x/2 - 2*x)
  back : ∀ x : ℝ, 0 ≤ x → |kernel q J T (-x-y)| ≤ factor q J T y * Real.exp (-3*x)

theorem factor_nonneg (hq : q.Prime) (J : ℕ) (T y : ℝ) : 0 ≤ factor q J T y :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast hq.pos)) (Real.exp_pos _).le

private theorem control (hq : q.Prime) (hv : 1 ≤ bandVariance J*T)
    (x E : ℝ) (hb : ∀ t ∈ Icc (0:ℝ) (Real.log q),
      -((x-y-t)^2)/(2*(bandVariance J*T)) ≤ -y/2 + bandVariance J*T/8 + E) :
    |kernel q J T (x-y)| ≤ factor q J T y * Real.exp E := by
  have hP : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hs : 1 ≤ Normal.scale (bandVariance J*T) := by
    exact (Normal.retained hv (le_refl 1)).trans
      (sub_nonneg.mp (Normal.mass_error hv (le_refl 1)).1)
  have h : ∀ t ∈ uIoc (0:ℝ) (Real.log q),
      ‖Normal.shape (bandVariance J*T) (x-y-t) / Normal.scale (bandVariance J*T)‖ ≤
        Real.exp (-y/2 + bandVariance J*T/8 + E) := by
    rw [uIoc_of_le hP.le]
    intro t ht
    rw [Real.norm_eq_abs,Normal.shape,abs_of_nonneg
      (div_nonneg (Real.exp_pos _).le (zero_le_one.trans hs))]
    exact (div_le_self (Real.exp_pos _).le hs).trans (Real.exp_le_exp.mpr (hb _ ⟨ht.1.le,ht.2⟩))
  have h' := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos hP,Real.exp_add] at h'
  rw [factor,mul_assoc,mul_comm (Real.log q)]
  exact h'

theorem kernel_bounds (hq : q.Prime) (hv : 1 ≤ bandVariance J*T)
    (hv' : bandVariance J*T ≤ T/100) (hp : Real.log q ≤ T/4)
    (hl : T/2 ≤ y) (hu : y ≤ 3*T/2) : Bounds q J T y := by
  have h := zero_lt_one.trans_le hv
  constructor
  · intro x
    apply control hq hv
    intro t ht
    linarith only [tangent h (1/2) (x-y-t),ht.1]
  · intro x hx
    apply control hq hv
    intro t ht
    linarith only [tangent h (-4) (x-y-t),ht.2,hp,hu,hv',hx,hv]
  · intro x _
    apply control hq hv
    intro t ht
    linarith only [tangent h 3 (-x-y-t),ht.1,hl,hv',hv]

theorem eventual_bounds (hq : q.Prime) (J : ℕ) (d D : ℝ) :
    ∀ᶠ T : ℝ in atTop, 0 ≤ T ∧ ∀ δ ∈ Icc d D, Bounds q J T (T+δ) := by
  have hκ : deficitKappa J ≤ 1 := by
    unfold deficitKappa
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) J]
  have hv : bandVariance J ≤ 1/100 := by
    unfold bandVariance
    nlinarith [kappa_pos J]
  have ht : Tendsto (fun T : ℝ => bandVariance J*T) atTop atTop :=
    tendsto_id.const_mul_atTop (bandVariance_pos J)
  filter_upwards [eventually_ge_atTop 0,ht.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (4*Real.log q),eventually_ge_atTop (-2*d),eventually_ge_atTop (2*D)]
    with T hT h₁ h₂ h₃ h₄
  refine ⟨hT, fun δ hδ => kernel_bounds hq h₁ ?_ ?_ ?_ ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hv hT]
  · linarith
  · linarith [hδ.1]
  · linarith [hδ.2]

#print axioms kernel_bounds
#print axioms eventual_bounds
end HilbertPolya.Spectral.PrimeBands.Powers
