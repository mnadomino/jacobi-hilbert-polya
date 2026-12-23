import Spectral.CompactWeil
import Spectral.OperatorEntire
import Spectral.XiQuotientSchwarz

/-! Normalize the finite Xi divisor at the symmetry center. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

open Complex Set Metric Filter
open scoped Topology Classical

namespace HilbertPolya.Spectral.PrimeBands

open Arithmetic

def normalizedCut (R : ℝ) (z : ℂ) : ℂ :=
  removed R (coord z) / removed R (coord 0)

theorem xi_center_nonzero : xi (1 / 2) ≠ 0 := by
  have hξ : Xi 0 ≠ 0 := by
    intro h
    have hpos := Translation.Theta.Xi_zero_re_pos
    rw [h, Complex.zero_re] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  simpa [Xi] using hξ

private theorem center_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  norm_num [norm_div]

private theorem critical_center {R : ℝ} {g : ℂ → ℂ}
    (hd : Differentiable ℂ g) (fac : ∀ w, xi w = removed R w * g w) :
    deriv g (1 / 2) = 0 := by
  have hs : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  have h1 := xi_log_reflect (1 / 2)
  have h2 := principal_reflect R (1 / 2)
  rw [hs] at h1 h2
  have a : logDeriv xi (1 / 2) = 0 := by linear_combination (1 / 2 : ℂ) * h1
  have b : principal R (1 / 2) = 0 := by linear_combination (1 / 2 : ℂ) * h2
  have hg := right_ne_zero_of_mul (show removed R (1 / 2) * g (1 / 2) ≠ 0 by
    rw [← fac]; exact xi_center_nonzero)
  have h := peeled hd fac (1 / 2) xi_center_nonzero
  rw [a, b, sub_zero, logDeriv_apply, div_eq_zero_iff] at h
  exact h.resolve_right hg

private theorem center_lower {R : ℝ} {g : ℂ → ℂ} (hr : 4 ≤ R)
    (fac : ∀ w, xi w = removed R w * g w) :
    -(Real.log 2 + massR R * Real.log (5 * R) + |Real.log ‖Xi 0‖|) ≤
      Real.log ‖g (1 / 2)‖ := by
  have hf := fac (1 / 2)
  have hne : removed R (1 / 2) * g (1 / 2) ≠ 0 := hf ▸ xi_center_nonzero
  have hc : Real.log ‖Xi 0‖ =
      Real.log ‖removed R (1 / 2)‖ + Real.log ‖g (1 / 2)‖ := by
    simp only [Xi, mul_zero, add_zero]
    rw [hf, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hne))
      (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hne))]
  have hp : ‖removed R (1 / 2)‖ ≤ Real.exp (massR R * Real.log (5 * R)) := by
    unfold massR
    rw [Finset.sum_mul, Real.exp_sum, removed, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s hs => ?_
    rw [norm_pow, Real.exp_nat_mul, Real.exp_log (by linarith)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have he : (1 / 2 : ℂ) - coord s = -(I * (s : ℂ)) := by unfold coord; ring
    rw [he, norm_neg, norm_mul, norm_I, one_mul]
    linarith [(mem_roots s R).mp hs]
  have hu := (Real.log_le_iff_le_exp
    (norm_pos_iff.mpr (left_ne_zero_of_mul hne))).mpr hp
  linarith [neg_abs_le (Real.log ‖Xi 0‖), Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

theorem eventually_cut_log (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R : ℝ in atTop,
    ∃ p : ℂ → ℂ, ∀ z : ℂ, ‖z‖ < R →
      normalizedCut R z = Xi z / Xi 0 * Complex.exp (-p z) ∧ ‖p z‖ ≤ ε * ‖z‖ ^ 2 := by
  obtain ⟨C, hC, outer⟩ := quotient_outer
  let K := |Real.log ‖Xi 0‖|
  have hK : 0 ≤ K := abs_nonneg _
  filter_upwards [disk_rates C ε hC hε, eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop (4 * (K + 1) / ε)] with R hR hr hlarge
  obtain ⟨g, hd, fac, hn⟩ := disk_quotient R hr
  let G (w : ℂ) := g (1 / 2 + w)
  let B := C * (2 * R) * Real.log (2 + 2 * R)
  let D := Real.log 2 + massR R * Real.log (5 * R)
  have hmass : 0 ≤ massR R := by unfold massR; positivity
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have := Real.log_nonneg (show 1 ≤ 2 + 2 * R by linarith)
    positivity
  have hD0 : 0 ≤ D := by
    dsimp [D]
    have := Real.log_nonneg (show 1 ≤ 5 * R by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    positivity
  have hg : Differentiable ℂ G := hd.comp (by fun_prop)
  have hg0 : deriv G 0 = 0 := by
    have h₀ : HasDerivAt g 0 ((1 / 2 : ℂ) + 0) := by
      have hh := (hd (1 / 2 : ℂ)).hasDerivAt
      rw [critical_center hd fac] at hh
      rw [add_zero]
      exact hh
    have h := h₀.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_add (1/2))
    change HasDerivAt G (0 * 1) 0 at h
    exact h.deriv.trans (zero_mul 1)
  have hloc (w : ℂ) (hw : w ∈ ball (0 : ℂ) (2 * R)) : ‖(1 / 2 : ℂ) + w‖ ≤ 3 * R := by
    exact (norm_add_le _ _).trans (by rw [center_norm]; linarith [mem_ball_zero_iff.mp hw])
  have hG (w : ℂ) (hw : w ∈ ball (0 : ℂ) (2 * R)) : ‖G w‖ ≤ Real.exp B := by
    change ‖g ((1 / 2 : ℂ) + w)‖ ≤ Real.exp B
    apply norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (5 * R))
      isBounded_ball hd.diffContOnCl ?_ (subset_closure ?_)
    · intro v hv
      rw [frontier_ball (0 : ℂ) (by linarith : 5 * R ≠ 0), mem_sphere, dist_zero_right] at hv
      exact outer R hr g fac v hv
    · exact mem_ball_zero_iff.mpr (by linarith [hloc w hw])
  obtain ⟨p, hp⟩ := quotient_schwarz (show 0 < 2 * R by linarith) hg
    (fun w hw => hn _ (hloc w hw)) hG
    (by simpa only [G, add_zero, D, K] using center_lower hr fac)
    (by linarith : 0 ≤ B + (D + K)) hg0
  refine ⟨fun z => p (I * z), fun z hz => ?_⟩
  have hz' : ‖I * z‖ < 2 * R / 2 := by rw [norm_mul, norm_I, one_mul]; linarith
  obtain ⟨hv, hb⟩ := hp (I * z) hz'
  have hcenter := fac (1 / 2)
  have hgcenter : g (1 / 2) ≠ 0 := hn _ (by rw [center_norm]; linarith)
  have hξ : Xi 0 ≠ 0 := by simpa [Xi] using xi_center_nonzero
  constructor
  · have hfac : Xi z = removed R (coord z) * (g (1 / 2) * Complex.exp (p (I * z))) := by
      have h := fac (coord z)
      change Xi z = _ at h
      simpa only [G, add_zero, coord, hv] using h
    unfold normalizedCut
    rw [hfac, show Xi 0 = removed R (coord 0) * g (1 / 2) from by
      simpa [Xi, coord] using hcenter]
    have hrem := left_ne_zero_of_mul (hcenter ▸ xi_center_nonzero)
    have he := Complex.exp_ne_zero (p (I * z))
    rw [Complex.exp_neg]
    field_simp [hrem, hgcenter, he, coord]
  · rw [norm_mul, norm_I, one_mul, show 2 * R / 2 = R by ring] at hb
    apply hb.trans
    have hcost := hR.2
    change 5 * (B + Real.log 3 + D) ≤ ε / 2 * R ^ 2 at hcost
    have he₁ : 4 * (K + 1) ≤ R * ε := (div_le_iff₀ hε).mp hlarge
    have he₂ : R * ε ≤ ε * R ^ 2 := by
      nlinarith [mul_nonneg hε.le (show 0 ≤ R ^ 2 - R by nlinarith)]
    have hcoef : 2 * (B + (D + K) + 1) ≤ ε * R ^ 2 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < R ^ 2 by positivity)).2
    calc
      _ ≤ (ε * R ^ 2) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = _ := by ring

theorem normalizedCut_uniform (r : ℝ) :
    TendstoUniformlyOn normalizedCut (fun z => Xi z / Xi 0) atTop (closedBall 0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc : Continuous (fun z => Xi z / Xi 0) := differentiable_Xi.continuous.div_const _
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hc.continuousOn
  let M := max 1 m
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt
    (ε / M) (by positivity)
  let b := δ / (r ^ 2 + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  filter_upwards [eventually_cut_log b hb, eventually_gt_atTop r] with R hR hr z hz
  have hzn : ‖z‖ ≤ r := by simpa [mem_closedBall] using hz
  obtain ⟨p, hp⟩ := hR
  obtain ⟨heq, hlog⟩ := hp z (hzn.trans_lt hr)
  have hpδ : dist (-p z) 0 < δ := by
    rw [dist_zero_right, norm_neg]
    apply hlog.trans_lt
    dsimp [b]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < r ^ 2 + 1)).2
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzn 2) hδ.le
    nlinarith
  have hexp := he hpδ
  rw [Complex.exp_zero, dist_eq_norm, norm_sub_rev] at hexp
  rw [heq, dist_eq_norm, show Xi z / Xi 0 - Xi z / Xi 0 * Complex.exp (-p z) =
    Xi z / Xi 0 * (1 - Complex.exp (-p z)) by ring, norm_mul]
  exact (mul_le_mul_of_nonneg_right ((hm z hz).trans (le_max_right _ _)) (norm_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hexp hM).trans_eq (by field_simp))

#print axioms eventually_cut_log
#print axioms normalizedCut_uniform

end HilbertPolya.Spectral.PrimeBands