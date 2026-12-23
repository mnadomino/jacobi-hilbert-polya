import Spectral.SelbergIdentity

/-! Real cutoffs for the elementary prime estimate. Both factors are
positive integers. Equality at either upper endpoint is included. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Dilation

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta


def T (f : ArithmeticFunction ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * g (x/n)

def D (g : ℝ → ℝ) (x : ℝ) := Real.log x * g x

variable (f h : ArithmeticFunction ℝ) (g : ℝ → ℝ) {x : ℝ}

theorem convolution (hx : 0 ≤ x) :
    T (f*h) g x = T f (T h g) x := by
  let S := Ioc 0 ⌊x⌋₊
  let P := (S ×ˢ S).filter (fun p => p.1*p.2 ≤ ⌊x⌋₊)
  let F := fun p : ℕ × ℕ => f p.1 * h p.2 * g (x/(p.1*p.2 : ℕ))
  have within : ∀ p ∈ P, p.1*p.2 ∈ S := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_Ioc.mpr ⟨Nat.mul_pos (mem_Ioc.mp a).1 (mem_Ioc.mp b).1,hb⟩
  trans ∑ p ∈ P, F p
  · rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1*p.2) within]
    apply sum_congr rfl
    intro n hn
    have ha := mem_Ioc.mp hn
    have eq : P.filter (fun p => p.1*p.2 = n) = n.divisorsAntidiagonal := by
      rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le ha.1.ne' ha.2]
      ext p
      simp only [P,S,mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1,a.2.symm ▸ ha.2⟩,a.2⟩⟩
    rw [eq,mul_apply,Finset.sum_mul]
    refine sum_congr rfl fun p hp => ?_
    simp only [F,(Nat.mem_divisorsAntidiagonal.mp hp).1]
  · unfold P
    rw [sum_filter,sum_product]
    apply sum_congr rfl
    intro n hn
    have hpos := (mem_Ioc.mp hn).1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have inner : S.filter (fun m => n*m ≤ ⌊x⌋₊) = Ioc 0 ⌊x/n⌋₊ := by
      ext m
      simp only [S,mem_filter,mem_Ioc,Nat.le_floor_iff hx,
        Nat.le_floor_iff (div_nonneg hx hn'.le),le_div_iff₀ hn',Nat.cast_mul]
      constructor
      · exact fun a => ⟨a.1.1,by rw [mul_comm]; exact a.2⟩
      · intro a
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        exact ⟨⟨a.1,(le_mul_of_one_le_right (Nat.cast_nonneg _) h1).trans a.2⟩,
          by rw [mul_comm]; exact a.2⟩
    rw [← sum_filter,inner,T,Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [F,Nat.cast_mul,div_div,mul_assoc]

theorem commute (hx : 0 < x) :
    D (T f g) x = T (f.pmul log) g x + T f (D g) x := by
  unfold D T
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  simp only [pmul_apply, log_apply, Real.log_div hx.ne' hn'.ne']
  ring

theorem mobius_log : (μ : ArithmeticFunction ℝ).pmul log = -(Λ * μ) := by
  have a := pmul_log_convolution (μ : ArithmeticFunction ℝ) ζ
  have z : (1 : ArithmeticFunction ℝ).pmul log = 0 := by
    ext n
    by_cases hn : n = 1 <;> simp [pmul_apply,one_apply,log_apply,hn]
  rw [coe_moebius_mul_coe_zeta,z,zeta_pmul,moebius_mul_log_eq_vonMangoldt] at a
  have b := congrArg (fun y : ArithmeticFunction ℝ => y * μ) a
  simp only [zero_mul,add_mul,mul_assoc,coe_zeta_mul_coe_moebius,mul_one] at b
  exact eq_neg_of_add_eq_zero_left b.symm

theorem interchange (hx : 0 < x) :
    D (T μ g) x + T Λ (T μ g) x = T μ (D g) x := by
  rw [commute _ _ hx, mobius_log, ← convolution _ _ _ hx.le]
  simp [T,ArithmeticFunction.neg_apply,neg_mul,Finset.sum_neg_distrib]

#print axioms convolution
#print axioms commute
#print axioms mobius_log
#print axioms interchange

end HilbertPolya.Spectral.PrimeBands.Dilation
