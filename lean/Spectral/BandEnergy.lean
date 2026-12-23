import Spectral.PrimeEnergy

/-! Convert integrated squared error to band error. All constants retain
the full length of the shift band. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set

variable {q J l : ℕ}

theorem band_cauchy (hq : q.Prime) (hl : 0 < l) {f : ℝ → ℝ}
    (hf : IntegrableOn f (bandDomain q J l))
    (hf2 : IntegrableOn (fun u => f u ^ 2) (bandDomain q J l)) :
    (∫ u in bandDomain q J l, |f u|) ^ 2 ≤
      volume.real (bandDomain q J l) * ∫ u in bandDomain q J l, f u ^ 2 := by
  let D := bandDomain q J l
  let V := volume.real D
  let I := ∫ u in D, |f u|
  have hV : 0 < V := by
    have hlog := Real.log_pos (show 1 < (q : ℝ) by exact_mod_cast hq.one_lt)
    unfold V D
    rw [bandDomain_eq hq,Real.volume_real_Icc]
    have hp : 0 < (l : ℝ) * Real.log q := by positivity
    exact lt_max_of_lt_left (by linarith)
  have hi : Integrable (fun u => 2 * V * I * |f u|) (volume.restrict D) :=
    hf.abs.const_mul _
  have hj : Integrable (fun u => V ^ 2 * f u ^ 2) (volume.restrict D) :=
    hf2.const_mul _
  have hc : Integrable (fun _ : ℝ => I ^ 2) (volume.restrict D) :=
    integrableOn_const measure_Icc_lt_top.ne
  have h : (∫ u in D, 2 * V * I * |f u|) ≤ ∫ u in D, V ^ 2 * f u ^ 2 + I ^ 2 := by
    refine integral_mono hi (hj.add hc) ?_
    intro u
    change 2 * V * I * |f u| ≤ V ^ 2 * f u ^ 2 + I ^ 2
    have e := sq_nonneg (V * |f u| - I)
    rw [sub_sq,mul_pow,sq_abs] at e
    linarith only [e]
  rw [integral_add hj hc,integral_const_mul,integral_const_mul,setIntegral_const,
    smul_eq_mul] at h
  change 2 * V * I * I ≤ V ^ 2 * (∫ u in D, f u ^ 2) + V * I ^ 2 at h
  change I ^ 2 ≤ V * ∫ u in D, f u ^ 2
  apply le_of_mul_le_mul_left _ hV
  linarith only [h]

/-- A full-band error budget can be shared among the finite choice,
midpoint approximation and truncation. -/
def Small (q J : ℕ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ l : ℕ in Filter.atTop,
    IntegrableOn (f l) (bandDomain q J l) ∧
    (∫ u in bandDomain q J l, |f l u|) ≤ c / bandM q J l

theorem combine_errors {f g h : ℕ → ℝ → ℝ}
    (h₁ : Small q J (fun l u => f l u - g l u))
    (h₂ : Small q J (fun l u => g l u - h l u))
    :
    Small q J (fun l u => f l u - h l u) := by
  intro c hc
  filter_upwards [h₁ (c/2) (by positivity),h₂ (c/2) (by positivity)] with l a b
  have d : IntegrableOn (fun u => f l u - h l u) (bandDomain q J l) := by
    simpa only [IntegrableOn,Pi.add_def,sub_add_sub_cancel] using a.1.add b.1
  refine ⟨d,?_⟩
  have ht := integral_mono d.abs (a.1.abs.add b.1.abs)
    (fun u => abs_sub_le (f l u) (g l u) (h l u))
  simp only [Pi.add_apply] at ht
  rw [integral_add a.1.abs b.1.abs] at ht
  exact ht.trans ((add_le_add a.2 b.2).trans_eq (by ring))

#print axioms combine_errors
#print axioms band_cauchy
end HilbertPolya.Spectral.PrimeBands
