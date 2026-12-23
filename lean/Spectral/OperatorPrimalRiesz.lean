import Spectral.OperatorContours
import Spectral.OperatorRootSplit
import Spectral.OperatorAnnulus
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HilbertPolya.Spectral.OperatorPrimalRiesz

open Filter Metric spectrum ContinuousLinearMap Module End
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/- The algebraic-closure proof follows Mathlib.Analysis.Complex.Polynomial.Basic
   (Chris Hughes, Junyan Xu and Yury Kudryashov, Apache-2.0). The narrow imports
   avoid pulling in that module's additional Galois theory. -/
local instance : IsAlgClosed ℂ := by
  apply IsAlgClosed.of_exists_root
  intro f _ hf
  have hd : 0 < f.degree := Polynomial.degree_pos_of_irreducible hf
  by_contra! h
  have hlim : Filter.Tendsto (fun z : ℂ => (f.eval z)⁻¹)
      (Filter.cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    apply Filter.tendsto_inv₀_cobounded.comp
    simpa only [tendsto_norm_atTop_iff_cobounded] using
      f.tendsto_norm_atTop hd tendsto_norm_cobounded_atTop
  have hv (z : ℂ) : (f.eval z)⁻¹ = 0 :=
    (f.differentiable.inv h).apply_eq_of_tendsto_cocompact z hlim
  have hzero : f = Polynomial.C 0 := Polynomial.funext fun z =>
    inv_injective (by simp [hv])
  simp [hzero] at hd

private theorem range_invariant {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A P : End ℂ V} (hcomm : Commute A P) :
    ∀ x ∈ P.range, A x ∈ P.range := by
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  have hmul : (P * A) y = (A * P) y := DFunLike.congr_fun hcomm.eq.symm y
  exact LinearMap.mem_range.mpr ⟨A y, (show P (A y) = A (P y) from hmul).trans
    (congrArg (fun v : V => A v) hy)⟩

private theorem range_fixed {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P : End ℂ V} (hP : P * P = P) {x : V} (hx : x ∈ P.range) :
    P x = x := by
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  have hmul : (P * P) y = P y := DFunLike.congr_fun hP y
  calc
    P x = P (P y) := congrArg (fun v : V => P v) hy.symm
    _ = P y := hmul
    _ = x := hy

private theorem invariant_le_of_roots {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : End ℂ V} {R W : Submodule ℂ V} [FiniteDimensional ℂ R]
    (hInv : ∀ x ∈ R, A x ∈ R)
    (hroot : ∀ z, R ⊓ genEigenspace A z ⊤ ≤ W) : R ≤ W := by
  let AR : End ℂ R := A.restrict hInv
  have hAR : A.comp R.subtype = R.subtype.comp AR := LinearMap.ext fun _ => rfl
  have hspan : (⨆ z : ℂ, genEigenspace AR z ⊤) = (⊤ : Submodule ℂ R) :=
    iSup_maxGenEigenspace_eq_top AR
  have hle : (⨆ z : ℂ, genEigenspace AR z ⊤) ≤ W.comap R.subtype := by
    apply iSup_le
    intro z w hw
    have hwR : R.subtype w ∈ R := w.property
    have hwA : R.subtype w ∈ genEigenspace A z ⊤ :=
      mapsTo_genEigenspace_of_comp R.subtype hAR z ⊤ hw
    exact hroot z ⟨hwR, hwA⟩
  rw [hspan] at hle
  intro x hx
  exact hle (show (⟨x, hx⟩ : R) ∈ (⊤ : Submodule ℂ R) from Submodule.mem_top)

private theorem range_eq_iSup {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A P : End ℂ V} (hcomm : Commute A P) (hP : P * P = P)
    [FiniteDimensional ℂ P.range] (c : ℂ → Prop)
    (hside : ∀ z, (c z → genEigenspace A z ⊤ ≤ P.range) ∧
      (¬ c z → genEigenspace A z ⊤ ≤ P.ker)) :
    P.range = ⨆ z : {z : ℂ // c z}, genEigenspace A z.val ⊤ := by
  let W : Submodule ℂ V := ⨆ z : {z : ℂ // c z}, genEigenspace A z.val ⊤
  have hback : W ≤ P.range := iSup_le fun z => (hside z.val).1 z.property
  have hfwd : P.range ≤ W := by
    apply invariant_le_of_roots (range_invariant hcomm)
    intro z x hx
    have hxR : x ∈ P.range := hx.1
    have hxA : x ∈ genEigenspace A z ⊤ := hx.2
    by_cases hz : c z
    · exact (le_iSup (fun q : {z : ℂ // c z} => genEigenspace A q.val ⊤) ⟨z, hz⟩) hxA
    · have hzero : P x = 0 := LinearMap.mem_ker.mp ((hside z).2 hz hxA)
      have hfix : P x = x := range_fixed hP hxR
      have hx0 : x = 0 := hfix.symm.trans hzero
      rw [hx0]
      exact W.zero_mem
  exact le_antisymm hfwd hback

private theorem rate_le {a b C : ℝ} (ha : 0 ≤ a)
    (h : ∀ k : ℕ, 0 < k → b^k ≤ C * a^k) : b ≤ a := by
  by_contra! hb
  have hb0 : 0 < b := ha.trans_lt hb
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb0.le)
    ((div_lt_one hb0).mpr hb)).const_mul C
  have hle : ∀ᶠ k : ℕ in atTop, 1 ≤ C * (a / b)^k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hb0 _), one_mul]
    exact h k hk
  have ht' : Tendsto (fun k : ℕ => C * (a / b)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht
  have : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht' hle
  norm_num at this

omit [CompleteSpace H] in
private theorem pow_norm_of_eigen (A : H →L[ℂ] H) {z : ℂ} {x : H}
    (hx : A x = z • x) (k : ℕ) : ‖(A^k) x‖ = ‖z‖^k * ‖x‖ := by
  have hpow : ∀ n : ℕ, (A^n) x = (z^n) • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' z]
      change A ((A^n) x) = _
      rw [ih, map_smul, hx, smul_smul, mul_comm]
  rw [hpow, norm_smul, norm_pow]

/-- The outer contour splits the primal generalized eigenspaces by modulus. -/
theorem root_sides {T : H →L[ℂ] H} {r : ℝ} (hr : 0 < r)
    (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) (z : ℂ) :
    (r < ‖z‖ → genEigenspace T.toLinearMap z ⊤ ≤
        (Contours.outer r T).toLinearMap.range) ∧
      (‖z‖ ≤ r → genEigenspace T.toLinearMap z ⊤ ≤
        (Contours.outer r T).toLinearMap.ker) := by
  let D := Contours.outer r T
  have hD : D * D = D := Contours.idempotent hr h
  have hc : Commute T D := Contours.commutes hr h
  have hP : D.toLinearMap * D.toLinearMap = D.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hD
  have hcomm : Commute T.toLinearMap D.toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hc.eq
  obtain ⟨a, b, C, ha, har, hrb, hC, hnear⟩ := Contours.estimates hr h
  have hbnd := hnear.self_of_nhds
  constructor
  · intro hz
    apply OperatorRootSplit.root_projection hcomm hP
    intro x hx he
    by_contra hx0
    have hb : ‖z‖ ≤ a := rate_le ha.le fun k hk => by
      have hh := (hbnd k hk).1 x hx
      rw [pow_norm_of_eigen T he k] at hh
      exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx0)
    exact (not_le_of_gt (har.trans hz)) hb
  · intro hz
    apply OperatorRootSplit.root_projection_zero hcomm
    intro x hx he
    by_contra hx0
    have hb : b ≤ ‖z‖ := rate_le (norm_nonneg z) fun k hk => by
      have hh := (hbnd k hk).2 x hx
      rw [pow_norm_of_eigen T he k] at hh
      have hdiv := le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx0)
      exact ((div_le_iff₀ hC).mp hdiv).trans_eq (mul_comm _ _)
    exact (not_le_of_gt (hz.trans_lt hrb)) hb

theorem range_eq_roots {T : H →L[ℂ] H} (hc : IsCompactOperator T) {r : ℝ}
    (hr : 0 < r) (h : sphere (0 : ℂ) r ⊆ resolventSet ℂ T) :
    (Contours.outer r T).toLinearMap.range =
      ⨆ z : {z : ℂ // r < ‖z‖}, genEigenspace T.toLinearMap z.val ⊤ := by
  let D := Contours.outer r T
  let P := D.toLinearMap
  have hD : D * D = D := Contours.idempotent hr h
  have hcommD : Commute T D := Contours.commutes hr h
  let : FiniteDimensional ℂ P.range :=
    Annulus.finite_of_compact_projection hD (Contours.compact hr h hc)
  have hP : P * P = P := congrArg ContinuousLinearMap.toLinearMap hD
  have hcomm : Commute T.toLinearMap P :=
    congrArg ContinuousLinearMap.toLinearMap hcommD.eq
  exact range_eq_iSup hcomm hP (fun z => r < ‖z‖) fun z =>
    ⟨(root_sides hr h z).1, fun hz => (root_sides hr h z).2 (le_of_not_gt hz)⟩

#check root_sides
#print axioms root_sides
#check range_eq_roots
#print axioms range_eq_roots
end HilbertPolya.Spectral.OperatorPrimalRiesz
