import Spectral.OperatorWeakBack
import Spectral.OperatorLaplace

/-! Ambient generator and its Laplace inverse in paper/quotient.tex §2.2.
The quotient by the orbit of zero identifies with X. This lets us use the
same strong Laplace theorem for X and for every closed orbit quotient. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace HilbertPolya.Spectral.Translation

variable {g d : X} {w : ℂ}

/-- The identity descends through the quotient by the orbit of zero. -/
private def unq : Y 0 →L[ℂ] X := by
  refine (I 0).liftQL (ContinuousLinearMap.id ℂ X) ?_
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (ContinuousLinearMap.id ℂ X).isClosed_ker
  rintro _ ⟨u, rfl⟩
  exact map_zero (τ u)

private theorem unq_q (x : X) : unq (q 0 x) = x := rfl

private theorem q_unq (y : Y 0) : q 0 (unq y) = y := by
  obtain ⟨x,rfl⟩ := q_surj 0 y
  rw [unq_q]

/-- The ambient orbit generator is iH. -/
def domainH : Submodule ℂ X := (domain 0).comap (q 0).toLinearMap

def H : domainH →ₗ[ℂ] X :=
  unq.toLinearMap.comp ((G 0).comp
    ((q 0).toLinearMap.restrict (p := domainH) (q := domain 0) (fun _ h => h)))

private theorem q_zero_H (x : domainH) :
    q 0 (H x) = G 0 ⟨q 0 x.val, x.property⟩ := q_unq _

theorem HasWeakDeriv.hasG_q (h : HasWeakDeriv g d) (K : X) :
    HasG (q K g) (q K (Complex.I • d)) := by
  have hd : HasDerivAt (fun t : ℝ => q K (τ t g)) (q K (-d)) 0 :=
    ((q K).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt
  simpa only [HasG, U_q, map_smul, map_neg, smul_smul, Complex.I_mul_I, neg_one_smul] using hd

theorem HasWeakDeriv.q_mem_domain (h : HasWeakDeriv g d) (K : X) : q K g ∈ domain K :=
  mem_domain.mpr ⟨_, h.hasG_q K⟩

theorem HasWeakDeriv.G_q (h : HasWeakDeriv g d) (K : X) :
    G K ⟨q K g, h.q_mem_domain K⟩ = q K (Complex.I • d) :=
  (G_eq_iff _).mpr (h.hasG_q K)

/-- The pullback domain is precisely the ambient weak derivative domain. -/
theorem mem_domainH : g ∈ domainH ↔ ∃ d : X, HasWeakDeriv g d := by
  constructor
  · intro hg
    obtain ⟨z,hz⟩ := mem_domain.mp (show q 0 g ∈ domain 0 from hg)
    have hd : HasDerivAt (fun t : ℝ => unq (U 0 t (q 0 g))) (unq (Complex.I • z)) 0 :=
      (unq.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (show HasDerivAt _ _ _ from hz)
    simp only [U_q, unq_q] at hd
    exact ⟨_, hasWeakDeriv_of_hasDerivAt hd⟩
  · rintro ⟨d,h⟩
    exact h.q_mem_domain 0

theorem H_eq (x : domainH) (h : HasWeakDeriv x.val d) : H x = Complex.I • d := by
  change unq (G 0 ⟨q 0 x.val, x.property⟩) = _
  rw [h.G_q 0, unq_q]

/-- The ambient Laplace operator before restricting its range to the graph domain. -/
def DH (w : ℂ) (hw : 1 < w.im) : X →L[ℂ] X := unq ∘L D 0 w hw ∘L q 0

private theorem q_zero_DH (hw : 1 < w.im) (x : X) :
    q 0 (DH w hw x) = D 0 w hw (q 0 x) := q_unq _

theorem DH_mem_domainH (hw : 1 < w.im) (x : X) : DH w hw x ∈ domainH := by
  change q 0 (DH w hw x) ∈ domain 0
  rw [q_zero_DH]
  exact D_mem_domain hw _

theorem H_DH (hw : 1 < w.im) (x : X) :
    H ⟨DH w hw x, DH_mem_domainH hw x⟩ - w • DH w hw x = x := by
  have hg := hasG_D hw (q 0 x)
  rw [← q_zero_DH] at hg
  have he := (G_eq_iff ⟨q 0 (DH w hw x), DH_mem_domainH hw x⟩).mpr hg
  change unq (G 0 ⟨q 0 (DH w hw x), DH_mem_domainH hw x⟩) - w • DH w hw x = x
  rw [he, map_add, map_smul, unq_q, unq_q, add_sub_cancel_right]

theorem DH_H (hw : 1 < w.im) (x : domainH) : DH w hw (H x - w • x.val) = x.val := by
  change unq (D 0 w hw (q 0 (H x - w • x.val))) = x.val
  rw [map_sub, map_smul, q_zero_H, D_G hw ⟨q 0 x.val, x.property⟩, unq_q]

theorem range_DH (hw : 1 < w.im) : Set.range (DH w hw) = (domainH : Set X) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact DH_mem_domainH hw y
  · intro hx
    exact ⟨_, DH_H hw ⟨x,hx⟩⟩

/-- The group is evaluated at negative time. -/
def dampedH (w : ℂ) (x : X) (t : ℝ) : X :=
  Complex.exp (Complex.I * w * t) • τ (-t) x

theorem norm_dampedH_le (w : ℂ) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖dampedH w x t‖ ≤ Real.exp ((1-w.im)*t) * ‖x‖ := by
  rw [dampedH, norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left ((τ (-t)).le_of_opNorm_le (norm_translate _) x)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, abs_neg, abs_of_nonneg ht]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

theorem dampedH_integrable (hw : 1 < w.im) (x : X) :
    IntegrableOn (dampedH w x) (Set.Ioi 0) := by
  unfold dampedH
  simpa only [damped, U_q, map_smul, unq_q, IntegrableOn] using
    unq.integrable_comp (damped_integrable hw (q 0 x))

theorem DH_apply (hw : 1 < w.im) (x : X) :
    DH w hw x = Complex.I • ∫ t in Set.Ioi 0, dampedH w x t := by
  change unq (D 0 w hw (q 0 x)) = _
  rw [D_apply, map_smul, ← unq.integral_comp_comm (damped_integrable hw (q 0 x))]
  simp only [damped, U_q, map_smul, unq_q, dampedH]

theorem DH_tendsto (hw : 1 < w.im) (x : X) :
    Tendsto (fun T : ℝ => Complex.I • ∫ t in (0 : ℝ)..T, dampedH w x t)
      atTop (𝓝 (DH w hw x)) := by
  rw [DH_apply]
  exact (intervalIntegral_tendsto_integral_Ioi 0 (dampedH_integrable hw x)
    tendsto_id).const_smul Complex.I

theorem norm_DH (hw : 1 < w.im) : ‖DH w hw‖ ≤ (w.im-1)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hw.le)) fun x => ?_
  rw [DH_apply, norm_smul, Complex.norm_I, one_mul]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hw) 0).mul_const ‖x‖)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => norm_dampedH_le w x
      (le_of_lt ht))).trans_eq ?_
  rw [integral_mul_const, integral_exp_mul_Ioi (sub_neg.mpr hw)]
  rw [mul_zero, Real.exp_zero, show 1 - w.im = -(w.im-1) from (neg_sub _ _).symm,
    neg_div_neg_eq, one_div]

/-- Equation (2.2) for any closed orbit quotient. -/
theorem D_q (K : X) (hw : 1 < w.im) (x : X) :
    D K w hw (q K x) = q K (DH w hw x) := by
  rw [D_apply, DH_apply, map_smul, ← (q K).integral_comp_comm (dampedH_integrable hw x)]
  simp only [damped, U_q, dampedH, map_smul]

theorem D_comp_q (K : X) (hw : 1 < w.im) :
    D K w hw ∘L q K = q K ∘L DH w hw :=
  ContinuousLinearMap.ext (D_q K hw)

/-- Surjectivity of q and the two resolvent ranges identify the exact domain. -/
theorem domain_eq_image (K : X) :
    (domain K : Set (Y K)) = q K '' (domainH : Set X) := by
  have hw : 1 < (2 * Complex.I).im := by norm_num
  rw [← range_D K hw, ← range_DH hw]
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := q_surj K z
    exact ⟨_, ⟨x,rfl⟩, (D_q K hw x).symm⟩
  · rintro ⟨_, ⟨x,rfl⟩, rfl⟩
    exact ⟨_, D_q K hw x⟩

theorem q_mem_domain (K : X) (x : domainH) : q K x.val ∈ domain K := by
  change q K x.val ∈ (domain K : Set (Y K))
  rw [domain_eq_image]
  exact ⟨x.val, x.property, rfl⟩

theorem G_q (K : X) (x : domainH) :
    G K ⟨q K x.val, q_mem_domain K x⟩ = q K (H x) := by
  obtain ⟨d,h⟩ := mem_domainH.mp x.property
  rw [H_eq x h]
  exact h.G_q K

/-- Every graph pair has a single weakly differentiable lift giving both entries. -/
theorem hasG_iff_weak_lift {K : X} {y z : Y K} :
    HasG y z ↔ ∃ g d : X, HasWeakDeriv g d ∧ q K g = y ∧ q K (Complex.I • d) = z := by
  constructor
  · intro h
    have hy : y ∈ (domain K : Set (Y K)) := mem_domain.mpr ⟨z,h⟩
    rw [domain_eq_image] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨d,hd⟩ := mem_domainH.mp hx
    exact ⟨x,d,hd,rfl,(hd.hasG_q K).unique h⟩
  · rintro ⟨x,d,hd,rfl,rfl⟩
    exact hd.hasG_q K

#check domainH
#print axioms domainH
#check H
#print axioms H
#check HasWeakDeriv.hasG_q
#print axioms HasWeakDeriv.hasG_q
#check HasWeakDeriv.q_mem_domain
#print axioms HasWeakDeriv.q_mem_domain
#check HasWeakDeriv.G_q
#print axioms HasWeakDeriv.G_q
#check mem_domainH
#print axioms mem_domainH
#check H_eq
#print axioms H_eq
#check DH
#print axioms DH
#check DH_mem_domainH
#print axioms DH_mem_domainH
#check H_DH
#print axioms H_DH
#check DH_H
#print axioms DH_H
#check range_DH
#print axioms range_DH
#check dampedH
#print axioms dampedH
#check norm_dampedH_le
#print axioms norm_dampedH_le
#check dampedH_integrable
#print axioms dampedH_integrable
#check DH_apply
#print axioms DH_apply
#check DH_tendsto
#print axioms DH_tendsto
#check norm_DH
#print axioms norm_DH
#check D_q
#print axioms D_q
#check D_comp_q
#print axioms D_comp_q
#check domain_eq_image
#print axioms domain_eq_image
#check q_mem_domain
#print axioms q_mem_domain
#check G_q
#print axioms G_q
#check hasG_iff_weak_lift
#print axioms hasG_iff_weak_lift

end HilbertPolya.Spectral.Translation
