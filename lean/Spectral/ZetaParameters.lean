import Spectral.XiSpectrum

/-! Identify the parameters and orders also on the vertical edges of
the closed strip, without invoking nonvanishing on Re w = 1. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic
open Complex Filter Topology

def NontrivialZero (w : ℂ) : Prop :=
  riemannZeta w = 0 ∧ (¬∃ n : ℕ, w = -2 * (n+1)) ∧ w ≠ 1

def coord (z : ℂ) := 1/2 + I*z
def parameter (w : ℂ) := -I*(w-1/2)

@[simp] theorem coord_parameter (w : ℂ) : coord (parameter w) = w := by
  rw [coord,parameter,← mul_assoc,mul_neg,I_mul_I]
  ring

@[simp] theorem parameter_coord (z : ℂ) : parameter (coord z) = z := by
  rw [parameter,coord,add_sub_cancel_left,← mul_assoc,neg_mul,I_mul_I]
  ring

private theorem ordinary (z : ℂ) (hz : z ∈ XiZeros) :
    coord z ≠ 0 ∧ coord z ≠ 1 ∧ Gammaℝ (coord z) ≠ 0 := by
  have hi : (coord z).im ≠ 0 := by
    simpa [coord,Complex.div_im] using Xi_off z hz
  refine ⟨ne_of_apply_ne im (by simpa using hi),ne_of_apply_ne im (by simpa using hi),?_⟩
  intro h
  obtain ⟨n,e⟩ := Gammaℝ_eq_zero_iff.mp h
  exact hi (by rw [e]; simp)

theorem Xi_iff (z : ℂ) : z ∈ XiZeros ↔ NontrivialZero (coord z) := by
  constructor
  · intro hz
    obtain ⟨h₀,h₁,_⟩ := ordinary z hz
    change xi (coord z) = 0 at hz
    rw [xi_eq_completed h₀ h₁] at hz
    have hc := (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) h₀) (sub_ne_zero.mpr h₁))
    refine ⟨by rw [riemannZeta_def_of_ne_zero h₀,hc,zero_div],?_,h₁⟩
    rintro ⟨n,e⟩
    have h := congrArg im e
    exact Xi_off z (show xi (coord z) = 0 by rw [xi_eq_completed h₀ h₁,hc,mul_zero])
      (by simpa [coord,Complex.div_im] using h)
  · rintro ⟨he,heven,ho⟩
    have hn : coord z ≠ 0 := by
      intro h
      rw [h,riemannZeta_zero] at he
      norm_num at he
    have hg : Gammaℝ (coord z) ≠ 0 := by
      intro h
      obtain ⟨n,e⟩ := Gammaℝ_eq_zero_iff.mp h
      cases n with
      | zero => exact hn (by simpa using e)
      | succ n => exact heven ⟨n,by simpa [neg_mul] using e⟩
    rw [riemannZeta_def_of_ne_zero hn,div_eq_zero_iff] at he
    change xi (coord z) = 0
    rw [xi_eq_completed hn ho,he.resolve_right hg,mul_zero]

private theorem germ {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) (hg : Gammaℝ s ≠ 0) :
    analyticOrderAt xi s = analyticOrderAt riemannZeta s := by
  let p : ℂ → ℂ := fun w ↦ 1 / 2 * w * (w - 1)
  let q : ℂ → ℂ := fun w ↦ (Gammaℝ w)⁻¹
  have hp : AnalyticAt ℂ p s :=
    (analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)
  have hq : AnalyticAt ℂ q s := differentiable_Gammaℝ_inv.analyticAt _
  have hp₀ : p s ≠ 0 := by simp [p, h₀, sub_ne_zero.mpr h₁]
  have hq₀ : q s ≠ 0 := inv_ne_zero hg
  have he : xi * q =ᶠ[𝓝 s] p * riemannZeta := by
    filter_upwards [eventually_ne_nhds h₀, eventually_ne_nhds h₁] with w hw hw'
    simp only [Pi.mul_apply, xi_eq_completed hw hw', riemannZeta_def_of_ne_zero hw,
      div_eq_mul_inv, mul_assoc, p, q]
  have e := analyticOrderAt_congr he
  rwa [analyticOrderAt_mul (differentiable_xi.analyticAt s) hq,
    analyticOrderAt_mul hp (analyticOn_riemannZeta s h₁),
    hp.analyticOrderAt_eq_zero.mpr hp₀, hq.analyticOrderAt_eq_zero.mpr hq₀,
    add_zero, zero_add] at e

theorem parameter_order {z : ℂ} (hz : z ∈ XiZeros) :
    XiOrder z = analyticOrderNatAt riemannZeta (coord z) := by
  obtain ⟨h₀,h₁,hg⟩ := ordinary z hz
  exact congrArg ENat.toNat ((Xi_order_eq_xi z).trans (germ h₀ h₁ hg))

def correspondence : XiZeros ≃ {w : ℂ // NontrivialZero w} where
  toFun z := ⟨coord z, (Xi_iff _).mp z.property⟩
  invFun w := ⟨parameter w, (Xi_iff _).mpr (by rw [coord_parameter]; exact w.property)⟩
  left_inv z := Subtype.ext (parameter_coord _)
  right_inv w := Subtype.ext (coord_parameter _)

theorem reality_iff : (∀ z ∈ XiZeros, z.im = 0) ↔ RiemannHypothesis := by
  constructor
  · intro h w hw ht ho
    have e := h (parameter w) ((Xi_iff _).mpr (by rw [coord_parameter]; exact ⟨hw,ht,ho⟩))
    norm_num [parameter,Complex.div_re] at e
    linarith
  · intro h z hz
    obtain ⟨hw,ht,ho⟩ := (Xi_iff z).mp hz
    have e := h _ hw ht ho
    norm_num [coord,Complex.div_re] at e
    linarith

#print axioms Xi_iff
#print axioms parameter_order
#print axioms correspondence
#print axioms reality_iff
end HilbertPolya.Spectral.Arithmetic
