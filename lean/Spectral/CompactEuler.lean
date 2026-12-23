import Spectral.LineExchange
import Spectral.VerticalInversion
import Spectral.LineDerivative
import Spectral.LinePair
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Trace section 5, step T05.6 (Fourier inversion of the Euler sum on Re w = 2).

Test class: complex-valued smooth compactly supported `f : ℝ → ℂ`.
The shared compact-test transform and decay estimates also serve the gamma and spectral terms.
Uses pilot results: `line_exchange` (LineExchange), `angular_invert`
(VerticalInversion), `line_sum` (LineDerivative), `euler_factor` (LinePair),
and the definitions `line`, `eulerTerm`, `wave`, `lineIntegral` (RightLine). -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Real
open MeasureTheory Complex Set Filter Topology
open HilbertPolya.Spectral.PrimeBands (line eulerTerm wave lineIntegral euler_factor angular_invert line_exchange line_sum)

namespace HilbertPolya.Spectral.CompactTrace
/-- Even part f_e(x) = (f(x)+f(-x))/2 (trace section 5, after (5.1)). -/
def fe (f : ℝ → ℂ) (x : ℝ) : ℂ := (f x + f (-x)) / 2

/-- J_f(w) = integral of f_e(x) e^{(w-1/2)x} dx (trace section 5). -/
def Jf (f : ℝ → ℂ) (w : ℂ) : ℂ :=
  ∫ x : ℝ, fe f x * Complex.exp ((w - 1 / 2) * (x : ℂ))

/-- Fourier transform with the manuscript's sign: f^(s) = integral of f(x) e^{x (i s)} dx. -/
def fhat (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp ((x : ℂ) * (Complex.I * s))

theorem fe_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fe f) := by
  unfold fe
  exact ((hf.add (hf.comp contDiff_neg)).div_const 2)

theorem fe_compact {f : ℝ → ℂ} (hc : HasCompactSupport f) : HasCompactSupport (fe f) := by
  have h2 : HasCompactSupport (fun x : ℝ => f (-x)) :=
    hc.comp_homeomorph (Homeomorph.neg ℝ)
  have h3 : HasCompactSupport (fun x : ℝ => f x + f (-x)) := hc.add h2
  have e : fe f = fun x : ℝ => (f x + f (-x)) * (1 / 2 : ℂ) := by
    funext x
    unfold fe
    ring
  rw [e]
  exact h3.mul_right

/-- Integration by parts on the whole line with a compactly supported smooth `h`
and `l != 0`: the derivative moves onto the exponential. -/
theorem ibp_step {h : ℝ → ℂ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) {l : ℂ}
    (hl : l ≠ 0) :
    ∫ x : ℝ, h x * Complex.exp (l * (x : ℂ)) =
      -((1 / l) * ∫ x : ℝ, deriv h x * Complex.exp (l * (x : ℂ))) := by
  have hd : Differentiable ℝ h := (contDiff_infty_iff_deriv.mp hs).1
  have hsd : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hs).2
  have hcont : Continuous h := hs.continuous
  have hdcont : Continuous (deriv h) := hsd.continuous
  have hE : Continuous fun x : ℝ => Complex.exp (l * (x : ℂ)) := by fun_prop
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (l * (x : ℂ)) / l)
      (Complex.exp (l * (x : ℂ))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => l * (x : ℂ)) l x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul l
    have h2 := (h1.cexp).div_const l
    convert h2 using 1
    field_simp
  have hI1 : Integrable (fun x : ℝ => h x * Complex.exp (l * (x : ℂ))) :=
    (hcont.mul hE).integrable_of_hasCompactSupport hc.mul_right
  have hI2 : Integrable (fun x : ℝ => deriv h x * (Complex.exp (l * (x : ℂ)) / l)) :=
    (hdcont.mul (hE.div_const l)).integrable_of_hasCompactSupport hc.deriv.mul_right
  have hI3 : Integrable (fun x : ℝ => h x * (Complex.exp (l * (x : ℂ)) / l)) :=
    (hcont.mul (hE.div_const l)).integrable_of_hasCompactSupport hc.mul_right
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := h) (v := fun x : ℝ => Complex.exp (l * (x : ℂ)) / l)
    (u' := deriv h) (v' := fun x : ℝ => Complex.exp (l * (x : ℂ)))
    (fun x _ => (hd x).hasDerivAt) (fun x _ => hv x) hI1 hI2 hI3
  rw [key, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  ring

/-- Crude bound: |int h e^{lx}| <= int |h(x)| e^{B|x|} whenever |Re l| <= B. -/
theorem base_bound {h : ℝ → ℂ} (hcont : Continuous h) (hc : HasCompactSupport h) (B : ℝ)
    {l : ℂ} (hl : |l.re| ≤ B) :
    ‖∫ x : ℝ, h x * Complex.exp (l * (x : ℂ))‖ ≤ ∫ x : ℝ, ‖h x‖ * Real.exp (B * |x|) := by
  have hint : Integrable (fun x : ℝ => ‖h x‖ * Real.exp (B * |x|)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hcont.norm.mul (by fun_prop)
    · exact hc.norm.mul_right
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) hint
    (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_mul, Complex.norm_exp]
  have hre : (l * (x : ℂ)).re = l.re * x := by simp [Complex.mul_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  calc l.re * x ≤ |l.re * x| := le_abs_self _
    _ = |l.re| * |x| := abs_mul _ _
    _ ≤ B * |x| := mul_le_mul_of_nonneg_right hl (abs_nonneg x)

/-- Induction on the order of decay. The constant is uniform in `l` on the strip. -/
theorem decay_aux (B : ℝ) : ∀ N : ℕ, ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
    ∃ C : ℝ, ∀ l : ℂ, |l.re| ≤ B →
      ‖∫ x : ℝ, h x * Complex.exp (l * (x : ℂ))‖ * (1 + ‖l‖) ^ N ≤ C := by
  intro N
  induction N with
  | zero =>
    intro h hs hc
    refine ⟨∫ x : ℝ, ‖h x‖ * Real.exp (B * |x|), fun l hl => ?_⟩
    simpa using base_bound hs.continuous hc B hl
  | succ N ih =>
    intro h hs hc
    obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, ∀ l : ℂ, |l.re| ≤ B →
        ‖∫ x : ℝ, h x * Complex.exp (l * (x : ℂ))‖ ≤ C0 :=
      ⟨_, fun l hl => base_bound hs.continuous hc B hl⟩
    have hsd : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hs).2
    obtain ⟨C1, hC1⟩ := ih (deriv h) hsd hc.deriv
    refine ⟨max (2 * |C1|) (|C0| * 2 ^ (N + 1)), fun l hl => ?_⟩
    by_cases hbig : 1 ≤ ‖l‖
    · have hl0 : l ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hbig
        linarith
      have hnorm : ‖∫ x : ℝ, h x * Complex.exp (l * (x : ℂ))‖ =
          (1 / ‖l‖) * ‖∫ x : ℝ, deriv h x * Complex.exp (l * (x : ℂ))‖ := by
        rw [ibp_step hs hc hl0, norm_neg, norm_mul, norm_div, norm_one]
      have hI := hC1 l hl
      have hpos : 0 < ‖l‖ := by linarith
      have hratio : (1 + ‖l‖) / ‖l‖ ≤ 2 := by
        rw [div_le_iff₀ hpos]
        linarith
      have hratio0 : 0 ≤ (1 + ‖l‖) / ‖l‖ := by positivity
      calc ‖∫ x : ℝ, h x * Complex.exp (l * (x : ℂ))‖ * (1 + ‖l‖) ^ (N + 1)
          = ((1 + ‖l‖) / ‖l‖) *
              (‖∫ x : ℝ, deriv h x * Complex.exp (l * (x : ℂ))‖ * (1 + ‖l‖) ^ N) := by
            rw [hnorm]
            field_simp
            ring
        _ ≤ ((1 + ‖l‖) / ‖l‖) * |C1| :=
            mul_le_mul_of_nonneg_left (hI.trans (le_abs_self _)) hratio0
        _ ≤ 2 * |C1| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
        _ ≤ max (2 * |C1|) (|C0| * 2 ^ (N + 1)) := le_max_left _ _
    · have hbig' : ‖l‖ < 1 := not_le.mp hbig
      have hC0l := hC0 l hl
      have hpow : (1 + ‖l‖) ^ (N + 1) ≤ 2 ^ (N + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      calc ‖∫ x : ℝ, h x * Complex.exp (l * (x : ℂ))‖ * (1 + ‖l‖) ^ (N + 1)
          ≤ |C0| * 2 ^ (N + 1) :=
            mul_le_mul (hC0l.trans (le_abs_self _)) hpow (by positivity) (abs_nonneg _)
        _ ≤ max (2 * |C1|) (|C0| * 2 ^ (N + 1)) := le_max_right _ _

/-- T05.3(i): exact evenization symmetry J_f(1-w) = J_f(w) (manuscript: "invariant under w -> 1-w"). -/
theorem Jf_symm (f : ℝ → ℂ) (w : ℂ) : Jf f (1 - w) = Jf f w := by
  unfold Jf
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have he : fe f (-x) = fe f x := by
    unfold fe
    rw [neg_neg]
    ring
  rw [he]
  congr 1
  push_cast
  ring

/-- T05.3(ii): rapid decrease of J_f on every bounded vertical strip |Re w| <= B
(for every N, the weighted bound (1+|Im w|)^N |J_f(w)| is uniformly bounded). -/
theorem Jf_decay {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (B : ℝ) (N : ℕ) :
    ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ B → (1 + |w.im|) ^ N * ‖Jf f w‖ ≤ C := by
  obtain ⟨C, hC⟩ := decay_aux (B + 1 / 2) N (fe f) (fe_smooth hf) (fe_compact hc)
  refine ⟨C, fun w hw => ?_⟩
  have hre : |(w - 1 / 2).re| ≤ B + 1 / 2 := by
    have e : (w - 1 / 2).re = w.re - 1 / 2 := by simp
    rw [e, abs_le]
    rw [abs_le] at hw
    constructor <;> linarith [hw.1, hw.2]
  have hle : (1 + |w.im|) ^ N ≤ (1 + ‖w - 1 / 2‖) ^ N := by
    apply pow_le_pow_left₀ (by positivity)
    have him : |w.im| ≤ ‖w - 1 / 2‖ := by
      have e : (w - 1 / 2).im = w.im := by simp
      rw [← e]
      exact Complex.abs_im_le_norm _
    linarith
  have h1 := hC (w - 1 / 2) hre
  unfold Jf
  calc (1 + |w.im|) ^ N * ‖∫ x : ℝ, fe f x * Complex.exp ((w - 1 / 2) * (x : ℂ))‖
      ≤ (1 + ‖w - 1 / 2‖) ^ N * ‖∫ x : ℝ, fe f x * Complex.exp ((w - 1 / 2) * (x : ℂ))‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = ‖∫ x : ℝ, fe f x * Complex.exp ((w - 1 / 2) * (x : ℂ))‖ * (1 + ‖w - 1 / 2‖) ^ N :=
        mul_comm _ _
    _ ≤ C := h1


/-- The test g(x) = f_e(x) e^{3x/2}. On the line w = 2+it, J_f(w) is the Fourier integral of g. -/
def gTest (f : ℝ → ℂ) (x : ℝ) : ℂ := fe f x * Complex.exp ((3 / 2 : ℂ) * (x : ℂ))

theorem Jf_line (f : ℝ → ℂ) (t : ℝ) :
    Jf f (line t) = ∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ)) := by
  unfold Jf gTest
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  unfold line
  ring

theorem gTest_cont {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : Continuous (gTest f) := by
  unfold gTest
  exact (fe_smooth hf).continuous.mul (by fun_prop)

theorem gTest_integrable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (gTest f) := by
  refine (gTest_cont hf).integrable_of_hasCompactSupport ?_
  unfold gTest
  exact (fe_compact hc).mul_right

/-- The Fourier integral t -> int g(x) e^{itx} dx is continuous and integrable, using
rapid decay of J_f on the line Re w = 2 (Jf_decay with B = 2, N = 2). -/
theorem line_fourier_int {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun t : ℝ => ∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))) := by
  obtain ⟨C, hC⟩ := Jf_decay hf hc 2 2
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => ∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))) volume := by
    apply Continuous.aestronglyMeasurable
    refine continuous_of_dominated
      (F := fun (t : ℝ) (x : ℝ) => gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ)))
      (bound := fun x => ‖gTest f x‖)
      (fun t => ((gTest_cont hf).mul (by fun_prop)).aestronglyMeasurable) ?_
      (gTest_integrable hf hc).norm ?_
    · intro t
      refine ae_of_all _ fun x => ?_
      simp [Complex.norm_exp]
    · exact ae_of_all _ fun x => by fun_prop
  have key : ∀ t : ℝ, ‖∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))‖ ≤
      |C| * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have him : (line t).im = t := by simp [line]
    have h := hC (line t) (by simp [line])
    rw [him, ← Real.norm_eq_abs] at h
    have hpos : (0 : ℝ) < (1 + ‖t‖) ^ 2 := by positivity
    have hI : ‖Jf f (line t)‖ * (1 + ‖t‖) ^ 2 ≤ |C| := by
      rw [mul_comm]
      exact h.trans (le_abs_self C)
    rw [← Jf_line, Real.rpow_neg (by positivity), Real.rpow_two]
    calc ‖Jf f (line t)‖ = (‖Jf f (line t)‖ * (1 + ‖t‖) ^ 2) * ((1 + ‖t‖) ^ 2)⁻¹ := by
          field_simp
      _ ≤ |C| * ((1 + ‖t‖) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hI (by positivity)
  exact Integrable.mono' ((integrable_one_add_norm (r := 2) (by norm_num)).const_mul |C|)
    hmeas (ae_of_all _ key)

/-- Finite support of the arithmetic coefficients for compactly supported f
(only finitely many n have f(log n)+f(-log n) != 0). -/
theorem mangoldt_support_finite (f : ℝ → ℂ) (hc : HasCompactSupport f) :
    (Function.support (fun n : ℕ =>
      ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
        (f (Real.log n) + f (-Real.log n)))).Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hc.isCompact.isBounded
  have hnot : ∀ x : ℝ, R < |x| → f x = 0 := by
    intro x hx
    by_contra hfx
    have hmem : x ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hfx)
    have h2 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h2
    linarith
  apply (Set.finite_Iic ⌊Real.exp R⌋₊).subset
  intro n hn
  have hn' : ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
      (f (Real.log n) + f (-Real.log n)) ≠ 0 := hn
  show n ≤ ⌊Real.exp R⌋₊
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact h0 ▸ Nat.zero_le _
  have hx : (0 : ℝ) < n := by exact_mod_cast hpos
  have hlog : |Real.log n| ≤ R := by
    by_contra hcon
    have hR' : R < |Real.log n| := not_le.mp hcon
    apply hn'
    rw [hnot (Real.log n) hR', hnot (-Real.log n) (by rw [abs_neg]; exact hR')]
    simp
  have hle : Real.log n ≤ R := (le_abs_self _).trans hlog
  exact Nat.le_floor ((Real.log_le_iff_le_exp hx).mp hle)

/-- Per-term Fourier inversion: the line integral of J_f(w) times the n-th Euler term. -/
theorem term_identity {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    lineIntegral (fun t : ℝ => (∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))) *
        eulerTerm n t) =
      (1 / 2 : ℂ) * (((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
        (f (Real.log n) + f (-Real.log n))) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [lineIntegral, eulerTerm]
  set F : ℝ → ℂ := fun t => ∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))
    with hFdef
  have hfac : ∀ t : ℝ, F t * eulerTerm n t =
      ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-2 * (Real.log n : ℂ))) *
        (F t * wave (Real.log n) t) := by
    intro t
    rw [euler_factor]
    ring
  have hA : lineIntegral (fun t => F t * wave (Real.log n) t) = gTest f (Real.log n) :=
    angular_invert (gTest f) (gTest_cont hf) (gTest_integrable hf hc)
      (line_fourier_int hf hc) (Real.log n)
  have hL : lineIntegral (fun t => F t * eulerTerm n t) =
      ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-2 * (Real.log n : ℂ))) *
        gTest f (Real.log n) := by
    rw [← hA]
    unfold lineIntegral
    simp_rw [hfac]
    rw [integral_const_mul]
    ring
  rw [hL]
  have hp : (0 : ℝ) < n := by exact_mod_cast hpos
  have hs : Real.sqrt n = Real.exp (Real.log n / 2) := by
    rw [Real.exp_half, Real.exp_log hp]
  have hsC : ((Real.sqrt n : ℝ) : ℂ) = Complex.exp ((Real.log n : ℂ) / 2) := by
    rw [hs, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have e1 : Complex.exp (-2 * (Real.log n : ℂ)) * Complex.exp ((3 / 2 : ℂ) * (Real.log n : ℂ)) =
      (Complex.exp ((Real.log n : ℂ) / 2))⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    ring
  unfold gTest fe
  rw [hsC]
  calc ((ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (-2 * (Real.log n : ℂ))) *
        ((f (Real.log n) + f (-Real.log n)) / 2 * Complex.exp ((3 / 2 : ℂ) * (Real.log n : ℂ)))
      = (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) *
          (f (Real.log n) + f (-Real.log n)) *
          (Complex.exp (-2 * (Real.log n : ℂ)) * Complex.exp ((3 / 2 : ℂ) * (Real.log n : ℂ))) := by
        ring
    _ = (1 / 2 : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) *
          (f (Real.log n) + f (-Real.log n)) * (Complex.exp ((Real.log n : ℂ) / 2))⁻¹ := by
        rw [e1]
    _ = (1 / 2 : ℂ) * (((ArithmeticFunction.vonMangoldt n : ℂ) /
          Complex.exp ((Real.log n : ℂ) / 2)) * (f (Real.log n) + f (-Real.log n))) := by
        ring

/-- T05.6 (trace section 5, Fourier inversion). For compact smooth f:
(i) the arithmetic coefficients are finitely supported, and
(ii) 2 * int_{(2)} J_f(w) (-sum_n Lambda(n) n^{-w}) dw/(2 pi i)
     = - sum_n Lambda(n) (f(log n) + f(-log n)) / sqrt n.
The line integral is `lineIntegral` of the pilot (dw/(2 pi i) = dt/(2 pi) on w = 2+it). -/
theorem euler_line_identity (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (Function.support (fun n : ℕ =>
        ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
          (f (Real.log n) + f (-Real.log n)))).Finite ∧
    2 * lineIntegral (fun t : ℝ => Jf f (line t) * (-(∑' n : ℕ, eulerTerm n t))) =
      -(∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
          (f (Real.log n) + f (-Real.log n))) := by
  refine ⟨mangoldt_support_finite f hc, ?_⟩
  have hJF : (fun t : ℝ => Jf f (line t) * (-(∑' n : ℕ, eulerTerm n t))) =
      fun t : ℝ => -((∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))) *
        ∑' n : ℕ, eulerTerm n t) := by
    funext t
    rw [Jf_line]
    ring
  have hHS := (line_exchange _ (line_fourier_int hf hc) (line_sum 0)).2
  have hneg : lineIntegral (fun t : ℝ => -((∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))) *
        ∑' n : ℕ, eulerTerm n t)) =
      -lineIntegral (fun t : ℝ => (∫ x : ℝ, gTest f x * Complex.exp ((t : ℂ) * Complex.I * (x : ℂ))) *
        ∑' n : ℕ, eulerTerm n t) := by
    unfold lineIntegral
    rw [integral_neg, neg_div]
  rw [hJF, hneg, ← hHS.tsum_eq, tsum_congr (fun n => term_identity hf hc n), tsum_mul_left]
  ring

end HilbertPolya.Spectral.CompactTrace

#print axioms HilbertPolya.Spectral.CompactTrace.euler_line_identity
#print axioms HilbertPolya.Spectral.CompactTrace.term_identity
#print axioms HilbertPolya.Spectral.CompactTrace.line_fourier_int


#print axioms HilbertPolya.Spectral.CompactTrace.Jf_symm
#print axioms HilbertPolya.Spectral.CompactTrace.Jf_decay
#print axioms HilbertPolya.Spectral.CompactTrace.mangoldt_support_finite
