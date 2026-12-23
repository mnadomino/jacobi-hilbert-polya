import Spectral.Dilation

/-! Exact error cancellation for the elementary prime limit. All
cutoffs are real. No asymptotic or nonvanishing hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta


def psi (x : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n
def error (x : ℝ) := psi x - x
def correction (c x : ℝ) := T log (fun _ => 1) x - T ζ id x + T ζ (fun _ => c) x
def residual (x : ℝ) := D error x + T Λ error x

variable {x : ℝ}

theorem unit (g : ℝ → ℝ) (hx : 1 ≤ x) : T 1 g x = g x := by
  have h : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  simp [T,one_apply,ite_mul,h]

theorem correction_eq (c x : ℝ) :
    correction c x = (∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n) -
      x * (∑ n ∈ Ioc 0 ⌊x⌋₊, (n : ℝ)⁻¹) + c * ⌊x⌋₊ := by
  have ht (g : ℝ → ℝ) : T ζ g x = ∑ n ∈ Ioc 0 ⌊x⌋₊, g (x/n) := by
    apply sum_congr rfl
    intro n hn
    simp [natCoe_apply,zeta_apply,(mem_Ioc.mp hn).1.ne']
  rw [correction,ht,ht,Finset.mul_sum]
  simp [T,log_apply,div_eq_mul_inv,mul_comm]

theorem inversion (c : ℝ) (hx : 1 ≤ x) :
    T μ (correction c) x = error x + c := by
  have hx' : 0 ≤ x := by linarith
  have h : T μ (correction c) x = T μ (T log (fun _ => 1)) x -
      T μ (T ζ id) x + T μ (T ζ (fun _ => c)) x := by
    simp only [T,correction,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [h,← convolution _ _ _ hx',← convolution _ _ _ hx',← convolution _ _ _ hx',
    moebius_mul_log_eq_vonMangoldt,coe_moebius_mul_coe_zeta,unit _ hx,unit _ hx]
  simp [T,error,psi]

theorem cancellation (c : ℝ) (hx : 1 ≤ x) :
    residual x = T μ (D (correction c)) x - c * (Real.log x + psi x) := by
  have h : T Λ (T μ (correction c)) x = T Λ error x + psi x * c := by
    rw [T,T,psi,Finset.sum_mul,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hn' := mem_Ioc.mp hn
    have low := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hn'.2
    rw [inversion c ((one_le_div (Nat.cast_pos.mpr hn'.1)).mpr low),mul_add]
  rw [← interchange _ (by linarith : 0 < x),h,D,inversion c hx,residual,D]
  ring

theorem second_identity (hx : 0 < x) :
    D residual x - T Λ residual x =
      D (D error) x + T (pmul Λ log) error x - T (Λ * Λ) error x := by
  have h : T Λ residual x = T Λ (D error) x + T Λ (T Λ error) x := by
    simp only [T,residual,mul_add,sum_add_distrib]
  have k : D residual x = D (D error) x + D (T Λ error) x := by
    rw [D,residual,mul_add]; rfl
  rw [k,h,commute Λ error hx,convolution _ _ _ hx.le]
  ring

theorem majorant (hx : 0 < x) :
    (Real.log x)^2 * |error x| ≤ T selbergCoeff (fun y => |error y|) x +
      |D residual x - T Λ residual x| := by
  have eq : (Real.log x)^2 * error x = (D residual x - T Λ residual x) +
      (T (Λ * Λ) error x - T (pmul Λ log) error x) := by
    rw [second_identity hx,D,D]
    ring
  have bound : |T (Λ * Λ) error x - T (pmul Λ log) error x| ≤
      T selbergCoeff (fun y => |error y|) x := by
    rw [T,T,← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => ?_)
    have h₁ : 0 ≤ (Λ * Λ) n := by
      rw [mul_apply]
      exact sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    have h₂ : 0 ≤ (pmul Λ log) n := by
      rw [pmul_apply,log_apply]
      exact mul_nonneg vonMangoldt_nonneg (vonMangoldt_nonneg.trans vonMangoldt_le_log)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂,selbergCoeff,
      ArithmeticFunction.add_apply,add_mul,add_comm]
  rw [← abs_of_nonneg (sq_nonneg (Real.log x)),← abs_mul,eq,add_comm (T selbergCoeff _ _)]
  exact (abs_add_le ..).trans (add_le_add le_rfl bound)

theorem selberg_zeta :
    selbergCoeff * (ζ : ArithmeticFunction ℝ) = log.pmul log := by
  rw [selbergCoeff,← selberg_identity,mul_comm,← mul_assoc,
    coe_zeta_mul_coe_moebius,one_mul]

theorem mass (hx : 1 ≤ x) :
    x * (∑ n ∈ Ioc 0 ⌊x⌋₊, selbergCoeff n / n) ≤
      x * (Real.log x)^2 + ∑ n ∈ Ioc 0 ⌊x⌋₊, selbergCoeff n := by
  have h0 : 0 ≤ x := by linarith
  have hf (y : ℝ) : T ζ (fun _ => 1) y = ⌊y⌋₊ := by
    calc
      _ = ∑ _ ∈ Ioc 0 ⌊y⌋₊, (1 : ℝ) := by
        apply sum_congr rfl
        intro n hn
        simp [natCoe_apply,zeta_apply,(mem_Ioc.mp hn).1.ne']
      _ = _ := by simp
  have hlog : T (log.pmul log) (fun _ => 1) x ≤ x * (Real.log x)^2 := by
    calc
      _ ≤ ∑ _ ∈ Ioc 0 ⌊x⌋₊, (Real.log x)^2 := by
        apply sum_le_sum
        intro n hn
        have h := mem_Ioc.mp hn
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h.1
        have h2 : (n : ℝ) ≤ x := (Nat.le_floor_iff h0).mp h.2
        simp only [pmul_apply, log_apply, mul_one, ← sq]
        exact pow_le_pow_left₀ (Real.log_nonneg h1)
          (Real.log_le_log (by linarith) h2) _
      _ = (⌊x⌋₊ : ℝ) * (Real.log x)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le h0) (sq_nonneg _)
  refine le_trans ?_ (add_le_add_left hlog _)
  rw [← selberg_zeta,convolution _ _ _ h0,T,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [hf]
  have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (x/n)).le
    (selbergCoeff_nonneg n)
  rw [show x * (selbergCoeff n / n) = selbergCoeff n * (x/n) by ring]
  exact h.trans_eq (by ring)

#print axioms mass
#print axioms correction_eq
#print axioms inversion
#print axioms cancellation
#print axioms second_identity
#print axioms majorant

end HilbertPolya.Spectral.PrimeBands.Dilation
