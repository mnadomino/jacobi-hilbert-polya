import Spectral.CompactCentral
import Spectral.SpectralLine

/-! Compact smooth tests against the actual finite Xi divisors. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Real Classical
open MeasureTheory Complex Set Filter Topology
open HilbertPolya.Spectral.Arithmetic
open HilbertPolya.Spectral.PrimeBands

namespace HilbertPolya.Spectral.CompactTrace

private def piece (f : ℝ → ℂ) (z : XiZeros) (x : ℝ) : ℂ :=
  f x * Complex.exp ((x : ℂ) * (Complex.I * z.val))

private theorem piece_int {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (z : XiZeros) : Integrable (piece f z) :=
  (hf.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right

private theorem pole_piece (f : ℝ → ℂ) (z : XiZeros) (x : ℝ) :
    gTest f x * Complex.exp (-(2 - coord z) * x) =
      (piece f z x + piece f (flip z) (-x)) / 2 := by
  have he : 3 / 2 * (x : ℂ) + -(2 - coord z) * x = x * (Complex.I * z.val) := by
    rw [coord]
    ring
  rw [gTest, mul_assoc, ← Complex.exp_add, he]
  simp only [piece, fe, Complex.ofReal_neg, show (flip z).val = -z.val from rfl,
    mul_neg, neg_mul, neg_neg]
  ring

private theorem pole {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (z : XiZeros) :
    let F := fun t => Jf f (line t) * (1 / (line t - coord z))
    Integrable F ∧ 2 * lineIntegral F =
      (∫ x in Set.Ioi (0 : ℝ), piece f z x) +
        ∫ x in Set.Iic (0 : ℝ), piece f (flip z) x := by
  dsimp only
  have ha : 0 < (2 - coord z).re := by
    rw [Complex.sub_re, Complex.re_ofNat]
    linarith [(coord_strip z).2]
  simp_rw [show ∀ t : ℝ, line t - coord z = 2 - coord z + Complex.I * t by
    intro t
    unfold line
    ring]
  obtain ⟨hi, h⟩ := laplace_line_complex (fun t => Jf f (line t)) (hJline_int hf hc) _ ha
  refine ⟨hi, ?_⟩
  have hinv (x : ℝ) :
      lineIntegral (fun t => Jf f (line t) * wave x t) = gTest f x := by
    simp_rw [Jf_line]
    exact angular_invert (gTest f) (gTest_cont hf) (gTest_integrable hf hc)
      (line_fourier_int hf hc) x
  simp_rw [hinv, pole_piece] at h
  rw [h, integral_div, integral_add (piece_int hf.continuous hc z).integrableOn
    (piece_int hf.continuous hc (flip z)).comp_neg.integrableOn,
    integral_comp_neg_Ioi, neg_zero]
  ring

private theorem sum_flip (R : ℝ) (g : XiZeros → ℂ) :
    (∑ z ∈ roots R, (XiOrder z : ℂ) * g (flip z)) =
      ∑ z ∈ roots R, (XiOrder z : ℂ) * g z := by
  refine Finset.sum_bij (fun z _ => flip z) (fun z hz => (flip_mem z R).mpr hz) ?_ ?_ ?_
  · intro z _ w _ h
    simpa only [PrimeBands.flip_flip] using congrArg PrimeBands.flip h
  · exact fun w hw => ⟨flip w, (flip_mem w R).mpr hw, flip_flip w⟩
  · intro z _
    rw [flip_order]

/-- The exact finite divisor contribution, with its actual analytic orders. -/
theorem finite_divisor_line {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (R : ℝ) :
    let F := fun t => Jf f (line t) * principal R (line t)
    Integrable F ∧ 2 * lineIntegral F = ∑ z ∈ roots R, (XiOrder z : ℂ) * fhat f z := by
  dsimp only
  let P (z : XiZeros) (t : ℝ) := Jf f (line t) * (1 / (line t - coord z))
  have hi (z : XiZeros) : Integrable (fun t => (XiOrder z : ℂ) * P z t) :=
    (pole hf hc z).1.const_mul _
  have he (t : ℝ) : Jf f (line t) * principal R (line t) =
      ∑ z ∈ roots R, (XiOrder z : ℂ) * P z t := by
    rw [PrimeBands.principal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun z _ => hi z), ?_⟩
  calc
    _ = ∑ z ∈ roots R, (XiOrder z : ℂ) * (2 * lineIntegral (P z)) := by
      rw [lineIntegral, integral_finsetSum _ (fun z _ => hi z), Finset.sum_div,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_const_mul, lineIntegral]
      ring
    _ = _ := by
      have hp (z : XiZeros) : 2 * lineIntegral (P z) =
          (∫ x in Ioi (0 : ℝ), piece f z x) +
            ∫ x in Iic (0 : ℝ), piece f (flip z) x := (pole hf hc z).2
      simp_rw [hp, mul_add]
      rw [Finset.sum_add_distrib, sum_flip R (fun z => ∫ x in Iic (0 : ℝ), piece f z x),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz := piece_int hf.continuous hc z
      rw [← mul_add, add_comm, intervalIntegral.integral_Iic_add_Ioi
        hz.integrableOn hz.integrableOn]
      rfl

private theorem right_integrable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Integrable (fun t => Jf f (line t) * logDeriv xi (line t)) := by
  have ha : Integrable (fun t : ℝ => Jf f (line t) * lineArch (line t)) := by
    refine (GG_line_int hf hc 2 (Or.inl rfl)).congr (ae_of_all _ fun t => ?_)
    show GG f _ = GG f (line t)
    unfold line
    congr 1
    push_cast
    ring
  have he := (line_exchange (fun t => Jf f (line t)) (hJline_int hf hc) (line_sum 0)).1
  refine (ha.sub he).congr (ae_of_all _ fun t => ?_)
  change Jf f (line t) * lineArch (line t) - Jf f (line t) * (∑' n, eulerTerm n t) =
    Jf f (line t) * logDeriv xi (line t)
  rw [line_log, mul_sub]

private theorem line_tail {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    let F := fun R t => Jf f (line t) * PrimeBands.principal R (line t)
    Tendsto (fun R : ℝ => (∫ t, F R t) - ∫ t in -R..R, F R t) atTop (𝓝 0) := by
  dsimp only
  let F (R t : ℝ) := Jf f (line t) * PrimeBands.principal R (line t)
  let tail (R : ℝ) := (Ioc (-R) R)ᶜ.indicator (F R)
  obtain ⟨C, hC⟩ := Jf_decay hf hc 2 4
  have hF (R : ℝ) : Integrable (F R) := (finite_divisor_line hf hc R).1
  have major : Integrable (fun t : ℝ => |C| * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (r := 2) (by norm_num)).const_mul _
  have lim : Tendsto (fun R => ∫ t, tail R t) atTop (𝓝 (∫ _ : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ major ?_
    · exact Eventually.of_forall fun R =>
        (hF R).aestronglyMeasurable.indicator measurableSet_Ioc.compl
    · filter_upwards [disk_rates 0 1 le_rfl zero_lt_one, eventually_ge_atTop (0 : ℝ)] with R hR hpos
      refine ae_of_all _ fun t => ?_
      unfold tail
      by_cases ht : t ∈ Ioc (-R) R
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht), norm_zero]
        positivity
      have htn : R ≤ |t| := le_of_not_gt fun hlt => ht ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
      have hsq : R ^ 2 ≤ (1 + |t|) ^ 2 := by gcongr; linarith
      have hd : (1 + |t|) ^ 4 * ‖Jf f (line t)‖ ≤ |C| := by
        have h := hC (line t) (by simp [line])
        simpa [line] using h.trans (le_abs_self C)
      rw [Set.indicator_of_mem (Set.mem_compl ht)]
      dsimp only [F]
      rw [norm_mul, Real.norm_eq_abs,
        Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        _ ≤ ‖Jf f (line t)‖ * (1 + |t|) ^ 2 * (1 + |t|) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((principal_norm R t).trans (hR.1.trans hsq))
              (norm_nonneg _)) (by positivity)
        _ = (1 + |t|) ^ 4 * ‖Jf f (line t)‖ := by ring
        _ ≤ |C| := hd
    · refine ae_of_all _ fun t => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |t|] with R ht
      have hin : t ∈ Ioc (-R) R := by
        exact ⟨(abs_lt.mp ht).1, (abs_lt.mp ht).2.le⟩
      exact (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hin) (F R)).symm
  rw [integral_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  unfold tail
  rw [integral_indicator measurableSet_Ioc.compl, setIntegral_compl measurableSet_Ioc (hF R),
    intervalIntegral.integral_of_le (neg_le_self hR)]

/-- Polynomial control after removing the entire finite divisor is sufficient for the
compact contour. The bound only concerns the quotient on the two horizontal edges. -/
theorem spectral_contour_of_edge_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (N : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (edge : ∀ᶠ R : ℝ in atTop, ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧ (∀ w, xi w = removed R w * g w) ∧
      (∀ w : ℂ, ‖w‖ ≤ 2 * R → g w ≠ 0) ∧
      ∀ a ∈ Icc (-1 : ℝ) 2, ∀ t, |t| = R →
        ‖logDeriv g (vertical a t)‖ ≤ K * (1 + R) ^ N) :
    (∑' z : XiZeros, (XiOrder z : ℂ) * fhat f z) =
      2 * lineIntegral (fun t => Jf f (line t) * logDeriv xi (line t)) := by
  let F (t : ℝ) := Jf f (line t) * logDeriv xi (line t)
  let P (R t : ℝ) := Jf f (line t) * PrimeBands.principal R (line t)
  have hi := right_integrable hf hc
  have hp (R : ℝ) : Integrable (P R) := (finite_divisor_line hf hc R).1
  obtain ⟨C, hC⟩ := Jf_decay hf hc 2 (N + 1)
  have he : Tendsto (fun R : ℝ => ∫ t in -R..R, F t - P R t) atTop (𝓝 0) := by
    have hm : Tendsto (fun R : ℝ => 3 * (|C| * K * (1 + R)⁻¹)) atTop (𝓝 0) := by
      have hr : Tendsto (fun R : ℝ => 1 + R) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      simpa using ((tendsto_inv_atTop_zero.comp hr).const_mul (|C| * K)).const_mul 3
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [edge, eventually_ge_atTop (4 : ℝ)] with R hR hr
    obtain ⟨g, hd, fac, hn, hg⟩ := hR
    let G (w : ℂ) := Jf f w * logDeriv g w
    have hright (t : ℝ) : G (vertical 2 t) = F t - P R t := by
      rw [show vertical 2 t = line t by simp [vertical, line]]
      unfold G F P
      rw [peeled hd fac _ (xi_right (by simp [line])), mul_sub]
    have hreflect (t : ℝ) : G (vertical (-1) t) = -G (vertical 2 (-t)) := by
      have hx : xi (vertical 2 (-t)) ≠ 0 := xi_right (by simp [vertical])
      have e : vertical (-1) t = 1 - vertical 2 (-t) := by
        unfold vertical
        push_cast
        ring
      simp only [G, e, Jf_symm]
      rw [peeled hd fac _ (by rw [xi_one_sub]; exact hx), peeled hd fac _ hx,
        xi_log_reflect, principal_reflect]
      ring
    have hdiff (w : ℂ) (hw : ‖w‖ ≤ 2 * R) : DifferentiableAt ℂ G w :=
      (Jf_differentiable hf hc w).mul ((hd.deriv w).div (hd w) (hn w hw))
    have hb (a : ℝ) (ha : a ∈ Icc (-1 : ℝ) 2) (t : ℝ) (ht : |t| = R) :
        ‖G (vertical a t)‖ ≤ |C| * K * (1 + R)⁻¹ := by
      have hs : |(vertical a t).re| ≤ 2 := by
        simpa [vertical] using (abs_le.mpr ⟨by linarith [ha.1], ha.2⟩ : |a| ≤ 2)
      have him : (vertical a t).im = t := by simp [vertical]
      have hz := (hC (vertical a t) hs).trans (le_abs_self C)
      rw [him] at hz
      rw [ht, pow_succ] at hz
      have hr' : 0 < 1 + R := by linarith
      dsimp only [G]
      rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ hr']
      calc
        _ ≤ ‖Jf f (vertical a t)‖ * (K * (1 + R) ^ N) * (1 + R) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg a ha t ht) (norm_nonneg _)) hr'.le
        _ = K * ((1 + R) ^ N * (1 + R) * ‖Jf f (vertical a t)‖) := by ring
        _ ≤ |C| * K := by rw [mul_comm |C| K]; exact mul_le_mul_of_nonneg_left hz hK
    simpa only [hright] using rect_bound G R _ hr hdiff hreflect hb
  have hwhole : Tendsto (fun R : ℝ => ∫ t in -R..R, F t) atTop (𝓝 (∫ t, F t)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hl := (hwhole.sub he).add (line_tail hf hc)
  rw [sub_zero, add_zero] at hl
  have hlim : Tendsto (fun R : ℝ => 2 * lineIntegral (P R)) atTop
      (𝓝 (2 * lineIntegral F)) := by
    refine ((hl.div_const (2 * (π : ℂ))).const_mul 2).congr (fun R => ?_)
    have eq : (∫ t in -R..R, F t) - (∫ t in -R..R, F t - P R t) +
        ((∫ t, P R t) - ∫ t in -R..R, P R t) = ∫ t, P R t := by
      rw [intervalIntegral.integral_sub hi.intervalIntegrable (hp R).intervalIntegrable]
      abel
    exact congrArg (fun z : ℂ => 2 * (z / (2 * (π : ℂ)))) eq
  refine tendsto_nhds_unique ((spectral_abs hf hc).2.hasSum.comp roots_exhaust) (hlim.congr ?_)
  exact fun R => (finite_divisor_line hf hc R).2

#print axioms HilbertPolya.Spectral.CompactTrace.spectral_contour_of_edge_bound
#print axioms HilbertPolya.Spectral.CompactTrace.finite_divisor_line
end HilbertPolya.Spectral.CompactTrace
