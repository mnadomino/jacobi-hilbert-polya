import Spectral.RightLine

/-! The Euler logarithm on the upward line in paper/trace.tex.
The factor of two from evenization belongs to `lineTest`. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology
open scoped Real

private theorem right_line_re (t : ℝ) : 1 < (line t).re := by
  norm_num [line, Complex.mul_re]

private theorem euler_eq_term (t : ℝ) :
    (fun n => eulerTerm n t) =
      LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (line t) := by
  funext n
  by_cases hn : n = 0
  · simp [hn, eulerTerm]
  rw [LSeries.term_of_ne_zero hn, eulerTerm,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), div_eq_mul_inv,
    ← Complex.exp_neg, Complex.natCast_log, neg_mul, mul_comm (line t)]

theorem line_sum (t : ℝ) : Summable (fun n => eulerTerm n t) := by
  rw [euler_eq_term]
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt (right_line_re t)

private theorem euler_sum_eq (t : ℝ) :
    ∑' n, eulerTerm n t = -logDeriv riemannZeta (line t) := by
  rw [euler_eq_term, logDeriv_apply, ← neg_div]
  exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (right_line_re t)

private theorem gamma_log {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s ∧
    logDeriv Complex.Gammaℝ s = (Complex.digamma (s / 2) - (Real.log π : ℂ)) / 2 := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (π : ℂ) ^ (-s / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp)
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id' s).neg
  have hd := (hneg.div_const 2).const_cpow (.inl hp)
  have hl : logDeriv (fun z : ℂ => (π : ℂ) ^ (-z / 2)) s = -(Real.log π : ℂ) / 2 := by
    rw [logDeriv_apply, hd.deriv, Complex.ofReal_log Real.pi_pos.le, div_eq_iff hc]
    ring
  have hn (m : ℕ) : s / 2 ≠ -(m : ℂ) := by
    apply ne_of_apply_ne Complex.re
    rw [Complex.neg_re, Complex.natCast_re]
    exact ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg m))
      (by norm_num [Complex.div_re]; positivity))
  have hh := (hasDerivAt_id' s).div_const 2
  have hg : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma _ hn).comp s hh.differentiableAt
  refine ⟨hd.differentiableAt.mul hg, ?_⟩
  unfold Complex.Gammaℝ
  rw [logDeriv_fun_mul (f := fun z : ℂ => (π : ℂ) ^ (-z / 2))
      (g := fun z => Complex.Gamma (z / 2)) s hc (Complex.Gamma_ne_zero hn)
      hd.differentiableAt hg,
    hl, hh.logDeriv_Gamma hn]
  ring

private theorem right_log {s : ℂ} (hs : 1 < s.re) :
    logDeriv xi s = lineArch s + logDeriv riemannZeta s := by
  have hpos := zero_lt_one.trans hs
  have h0 : s ≠ 0 := ne_of_apply_ne Complex.re (by simpa using hpos.ne')
  have h1 : s ≠ 1 := ne_of_apply_ne Complex.re (by simpa using hs.ne')
  have hz : riemannZeta s ≠ 0 := by
    have h := LSeries_one_mul_Lseries_moebius hs
    rw [LSeries_one_eq_riemannZeta hs] at h
    exact left_ne_zero_of_mul_eq_one h
  have he : xi =ᶠ[𝓝 s] (fun z => 1 / 2 * (z * (z - 1) * Complex.Gammaℝ z * riemannZeta z)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz'
    have hz1 : 1 < z.re := hz'
    rw [xi_eq_zeta (zero_lt_one.trans hz1) (ne_of_apply_ne Complex.re (by simpa using hz1.ne')),
      Complex.Gammaℝ_def]
    simp only [mul_assoc]
  obtain ⟨hdg, hlg⟩ := gamma_log hpos
  have hpoly : s * (s - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have hdpoly : DifferentiableAt ℂ (fun z : ℂ => z * (z - 1)) s := by fun_prop
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hpos
  rw [(logDeriv_congr_nhds he).eq_of_nhds, logDeriv_const_mul s (1 / 2) (by norm_num),
    logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) (g := riemannZeta)
      s (mul_ne_zero hpoly hg) hz (hdpoly.mul hdg) (differentiableAt_riemannZeta h1),
    logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1)) (g := Complex.Gammaℝ)
      s hpoly hg hdpoly hdg, hlg,
    logDeriv_fun_mul (f := fun z : ℂ => z) (g := fun z => z - 1) s h0
      (sub_ne_zero.mpr h1) (by fun_prop) (by fun_prop), logDeriv_id',
    logDeriv_apply (fun z : ℂ => z - 1), ((hasDerivAt_id' s).sub_const 1).deriv]
  rfl

theorem line_log (t : ℝ) :
    logDeriv xi (line t) = lineArch (line t) - ∑' n, eulerTerm n t := by
  rw [right_log (right_line_re t), euler_sum_eq, sub_neg_eq_add]

#check line_sum
#check line_log
#print axioms line_sum
#print axioms line_log

end HilbertPolya.Spectral.PrimeBands
