import Spectral.OperatorUnitary
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Arithmetic lower bound on an interior strip line, for the actual disk kernel. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorEdge
open Complex MeasureTheory Set
open scoped ArithmeticFunction.Moebius

/-- The reciprocal zeta Dirichlet series is uniformly bounded on each
fixed vertical line strictly to the right of one. -/
theorem zeta_lower_line {σ : ℝ} (hσ : 1 < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s.re = σ → c ≤ ‖riemannZeta s‖ := by
  let B := 1 + ∑' n : ℕ, ‖LSeries.term 1 (σ:ℂ) n‖
  have hA : 0 ≤ ∑' n : ℕ, ‖LSeries.term 1 (σ:ℂ) n‖ :=
    tsum_nonneg fun _ => norm_nonneg _
  have hB : 0 < B := by dsimp [B]; linarith
  have main : LSeriesSummable 1 (σ:ℂ) := LSeriesSummable_one_iff.mpr (by simpa using hσ)
  refine ⟨1/B,by positivity,fun s hs => ?_⟩
  have hs' : 1 < s.re := hs ▸ hσ
  let μc : ℕ → ℂ := fun n => ((μ n : ℤ) : ℂ)
  have hm : LSeriesSummable μc s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs'
  have hle (n : ℕ) : ‖LSeries.term μc s n‖ ≤ ‖LSeries.term 1 (σ:ℂ) n‖ := by
    have hn : ‖μc n‖ ≤ ‖(1 : ℕ → ℂ) n‖ := by
      simp only [μc,Pi.one_apply,norm_one,Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    refine (LSeries.norm_term_le s hn).trans_eq ?_
    simp only [LSeries.norm_term_eq,hs,ofReal_re]
  have invBound : ‖LSeries μc s‖ ≤ B := by
    refine (norm_tsum_le_tsum_norm hm.norm).trans ?_
    exact (hm.norm.tsum_le_tsum hle main.norm).trans (by dsimp [B]; linarith)
  have e := LSeries_one_mul_Lseries_moebius hs'
  rw [LSeries_one_eq_riemannZeta hs'] at e
  change riemannZeta s * LSeries μc s = 1 at e
  have en := congrArg (fun x : ℂ => ‖x‖) e
  rw [norm_mul,norm_one] at en
  apply (div_le_iff₀ hB).2
  calc
    1 = ‖riemannZeta s‖ * ‖LSeries μc s‖ := en.symm
    _ ≤ ‖riemannZeta s‖ * B := mul_le_mul_of_nonneg_left invBound (norm_nonneg _)

private theorem gamma_norm_upper {s : ℂ} (hs : 0 < s.re) :
    ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp hx), sub_re, one_re,
    norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem sin_pi_bound (z : ℂ) : ‖sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
  have h : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
    rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos Real.pi_pos]
  rw [← h, sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_two]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp, norm_exp, mul_I_re, mul_I_re, neg_im, neg_neg, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr (le_abs_self _))
    (Real.exp_le_exp.mpr (neg_le_abs _))

/-- Reflection gives the needed exponential lower bound, without an
asymptotic expansion of Gamma. -/
theorem gamma_lower {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    Real.pi / Real.Gamma (1-s.re) * Real.exp (- (Real.pi * |s.im|)) ≤ ‖Gamma s‖ := by
  have hpos : 0 < (1-s).re := by simpa using sub_pos.mpr hs'
  have hne := Gamma_ne_zero_of_re_pos hpos
  have e : (Gamma s)⁻¹ = Gamma (1 - s) * (sin (Real.pi * s) / Real.pi) := by
    calc
      _ = Gamma (1 - s) * (Gamma s * Gamma (1 - s))⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      _ = _ := by rw [Gamma_mul_Gamma_one_sub, inv_div]
  have invBound : ‖Gamma s‖⁻¹ ≤
      Real.Gamma (1-s.re) / Real.pi * Real.exp (Real.pi * |s.im|) := by
    rw [← norm_inv, e, norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
    have hG : ‖Gamma (1-s)‖ ≤ Real.Gamma (1-s.re) := by
      simpa only [sub_re,one_re] using gamma_norm_upper hpos
    calc
      _ ≤ Real.Gamma (1-s.re) * (Real.exp (Real.pi * |s.im|) / Real.pi) :=
        mul_le_mul hG (div_le_div_of_nonneg_right (sin_pi_bound s) Real.pi_pos.le)
          (by positivity) (Real.Gamma_pos_of_pos (sub_pos.mpr hs')).le
      _ = _ := by ring
  have hγ : 0 < Real.Gamma (1-s.re) := Real.Gamma_pos_of_pos (sub_pos.mpr hs')
  have hΓ : 0 < ‖Gamma s‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hs)
  have hcoef : 0 < Real.Gamma (1-s.re) / Real.pi * Real.exp (Real.pi * |s.im|) := by positivity
  have h := (inv_le_inv₀ hcoef (inv_pos.mpr hΓ)).2 invBound
  simpa only [mul_inv,inv_div,← Real.exp_neg,inv_inv] using h

private theorem xi_lower_line :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s.re = 5/4 →
      c * Real.exp (-(Real.pi/2)*|s.im|) ≤ ‖Arithmetic.xi s‖ := by
  obtain ⟨Z,hZ,hz⟩ := zeta_lower_line (σ := 5/4) (by norm_num)
  let A : ℝ := (1/2)*(5/4)*(1/4)*Real.pi^(-(5/4:ℝ)/2)
  let B : ℝ := Real.pi / Real.Gamma (1-(5/4:ℝ)/2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by
    exact div_pos Real.pi_pos (Real.Gamma_pos_of_pos (by norm_num))
  refine ⟨A*B*Z,by positivity,fun s hs => ?_⟩
  have hs0 : 0 < s.re := by rw [hs]; norm_num
  have hs1 : s ≠ 1 := by intro he; rw [he,one_re] at hs; norm_num at hs
  have hre : (s / 2).re = (5/4:ℝ)/2 := by rw [div_ofNat_re,hs]
  have him : |(s/2).im| = |s.im|/2 := by rw [div_ofNat_im,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hg := gamma_lower (s := s/2) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [hre,him, show -(Real.pi * (|s.im|/2)) = -(Real.pi/2)*|s.im| by ring] at hg
  have hp : (-(s:ℂ)/2).re = -(5/4:ℝ)/2 := by rw [div_ofNat_re,neg_re,hs]
  have hleft : (5/4:ℝ) ≤ ‖s‖ := hs ▸ re_le_norm s
  have hright : (1/4:ℝ) ≤ ‖s-1‖ := by
    have h := re_le_norm (s-1)
    rw [sub_re,hs,one_re] at h
    linarith
  have hA' : A ≤ (1/2)*‖s‖*‖s-1‖*Real.pi^(-(5/4:ℝ)/2) := by
    dsimp only [A]
    gcongr
  rw [Arithmetic.xi_eq_zeta hs0 hs1]
  simp only [norm_mul,norm_div,norm_one,Complex.norm_two, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,hp]
  calc
    A*B*Z * Real.exp (-(Real.pi/2)*|s.im|) =
        A*(B*Real.exp (-(Real.pi/2)*|s.im|))*Z := by ring
    _ ≤ ((1/2)*‖s‖*‖s-1‖*Real.pi^(-(5/4:ℝ)/2))*‖Gamma (s/2)‖*‖riemannZeta s‖ := by
      exact mul_le_mul (mul_le_mul hA' hg (by positivity) (hA.le.trans hA')) (hz s hs)
        hZ.le (by positivity)

def edgePoint (x : ℝ) : ℂ := (x:ℂ) - (3/4:ℂ)*Complex.I

theorem edgePoint_mem (x : ℝ) : |(edgePoint x).im| < 1 := by
  norm_num [edgePoint,sub_im,mul_I_im,div_ofNat_re]

private theorem cosh_re_formula (z : ℂ) : (cosh z).re = Real.cosh z.re * Real.cos z.im := by
  rw [cosh,div_ofNat_re,add_re,exp_re,exp_re,neg_re,neg_im,Real.cos_neg,Real.cosh_eq]
  ring

/-- The actual disk evaluation has an arithmetic lower bound at both ends
of the line with imaginary part -3/4. -/
theorem edge_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ,
      c * Real.exp (-(Real.pi / 2) * |x|) ≤ ‖diskEval (diskUnitary Theta.K) (stripB (edgePoint x))‖ := by
  obtain ⟨A,hA,hxi⟩ := xi_lower_line
  let C := Real.cos (stripD * (-(3/4:ℝ)))
  have hC : 0 < C := by
    apply Real.cos_pos_of_mem_Ioo
    dsimp [C,stripD]
    constructor <;> linarith [Real.pi_pos]
  have hD : 0 < Real.sqrt stripD := Real.sqrt_pos.2 (by unfold stripD; positivity)
  refine ⟨A*C / Real.sqrt stripD, by positivity,fun x => ?_⟩
  let z := edgePoint x
  let s : ℂ := 1/2+Complex.I*z
  have hs : s.re = 5/4 := by norm_num [s,z,edgePoint,add_re,div_ofNat_re,I_mul_re,sub_im,mul_I_im]
  have hi : s.im = x := by norm_num [s,z,edgePoint,add_im,div_ofNat_im,I_mul_im,sub_re,mul_I_re]
  have hc : C ≤ ‖cosh (stripD*z)‖ := by
    have hy : ((stripD:ℂ)*z).im = stripD * (-(3/4:ℝ)) := by
      norm_num [z,edgePoint,mul_im,sub_im,mul_I_im,div_ofNat_re]
    refine le_trans ?_ (re_le_norm _)
    rw [cosh_re_formula,hy]
    have one_le (t : ℝ) : 1 ≤ Real.cosh t := by
      by_contra! h
      have hh := mul_pos (sub_pos.mpr h) (add_pos zero_lt_one (Real.cosh_pos t))
      nlinarith only [hh,Real.cosh_sq_sub_sinh_sq t,sq_nonneg (Real.sinh t)]
    exact le_mul_of_one_le_left hC.le (one_le _)
  have ha := hxi s hs
  rw [hi] at ha
  change A * Real.exp (-(Real.pi/2)*|x|) ≤ ‖Arithmetic.Xi z‖ at ha
  rw [diskUnitary_K z (edgePoint_mem x),stripP,div_div_eq_mul_div,norm_div,norm_mul,
    Complex.norm_of_nonneg hD.le]
  calc
    _ = (A*Real.exp (-(Real.pi/2)*|x|))*C/Real.sqrt stripD := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul ha hc hC.le (norm_nonneg _)) hD.le

theorem edge_log_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      -C*(1+|x|) ≤ Real.log ‖diskEval (diskUnitary Theta.K) (stripB (edgePoint x))‖ := by
  obtain ⟨c,hc,h⟩ := edge_lower
  refine ⟨|Real.log c|+Real.pi/2, by linarith [abs_nonneg (Real.log c),Real.pi_pos],fun x => ?_⟩
  have hl := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (h x)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  have hc' : -|Real.log c| ≤ Real.log c := (abs_le.mp le_rfl).1
  have hx : -(|Real.log c|+Real.pi/2)*(1+|x|) ≤ Real.log c + -(Real.pi/2)*|x| := by
    nlinarith only [hc',Real.pi_pos,mul_nonneg (abs_nonneg (Real.log c)) (abs_nonneg x)]
  exact hx.trans hl

#check zeta_lower_line
#check gamma_lower
#check edge_lower
#check edge_log_lower
#print axioms zeta_lower_line
#print axioms gamma_lower
#print axioms edge_lower
#print axioms edge_log_lower

end HilbertPolya.Spectral.Translation.OperatorEdge
