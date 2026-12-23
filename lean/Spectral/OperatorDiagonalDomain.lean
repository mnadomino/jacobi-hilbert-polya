import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false

noncomputable section

namespace HilbertPolya.Spectral.OperatorDiagonalDomain

open scoped InnerProductSpace ENNReal
open Filter Topology

variable {ι : Type*} {E : ι → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

/-- The maximal domain for multiplication by a real sequence. -/
def domain (a : ι → ℝ) : Submodule ℂ (lp E 2) where
  carrier := {x | Memℓp (fun i => (a i : ℂ) • x i) 2}
  zero_mem' := by simpa using (zero_mem_ℓp' (E := E) (p := 2))
  add_mem' := by
    intro x y hx hy
    change Memℓp (fun i => (a i : ℂ) • x i) 2 at hx
    change Memℓp (fun i => (a i : ℂ) • y i) 2 at hy
    change Memℓp (fun i => (a i : ℂ) • (x + y) i) 2
    simpa only [lp.coeFn_add, Pi.add_apply, smul_add] using (show Memℓp (fun i => (a i : ℂ) • x i + (a i : ℂ) • y i) 2 from hx.add hy)
  smul_mem' := by
    intro c x hx
    change Memℓp (fun i => (a i : ℂ) • x i) 2 at hx
    change Memℓp (fun i => (a i : ℂ) • (c • x) i) 2
    simpa only [lp.coeFn_smul, Pi.smul_apply, smul_comm (a _ : ℂ) c] using (show Memℓp (fun i => c • ((a i : ℂ) • x i)) 2 from hx.const_smul c)

/-- Multiplication by a real sequence as a partially defined linear map. -/
def diagonal (a : ι → ℝ) : lp E 2 →ₗ.[ℂ] lp E 2 where
  domain := domain a
  toFun :=
    { toFun := fun x => ⟨fun i => (a i : ℂ) • (x : lp E 2) i, x.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext i
        show (a i : ℂ) • ((x : lp E 2) i + (y : lp E 2) i) = _
        exact smul_add _ _ _
      map_smul' := by
        intro c x
        apply Subtype.ext
        funext i
        show (a i : ℂ) • (c • (x : lp E 2) i) = c • ((a i : ℂ) • (x : lp E 2) i)
        exact smul_comm _ _ _ }

@[simp]
theorem eval (a : ι → ℝ) (x : (diagonal (E := E) a).domain) (i : ι) :
    diagonal a x i = (a i : ℂ) • (x : lp E 2) i := rfl

theorem diagonal_single [DecidableEq ι] (a : ι → ℝ) (i : ι) (v : E i) (j : ι) :
    (a j : ℂ) • lp.single 2 i v j = lp.single 2 i ((a i : ℂ) • v) j := by
  by_cases h : j = i
  · subst j
    simp
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, smul_zero]

theorem single_mem [DecidableEq ι] (a : ι → ℝ) (i : ι) (v : E i) :
    lp.single 2 i v ∈ (diagonal (E := E) a).domain := by
  change Memℓp (fun j => (a j : ℂ) • lp.single 2 i v j) 2
  simpa only [diagonal_single] using lp.memℓp (lp.single 2 i ((a i : ℂ) • v))

theorem dense_domain (a : ι → ℝ) : Dense ((diagonal (E := E) a).domain : Set (lp E 2)) := by
  classical
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x) ?_
  exact Eventually.of_forall fun s => Submodule.sum_mem _ (fun i _ => single_mem a i (x i))

theorem selfAdjoint [∀ i, CompleteSpace (E i)] (a : ι → ℝ) :
    (diagonal (E := E) a).adjoint = diagonal a := by
  classical
  let T := diagonal (E := E) a
  have hT : Dense (T.domain : Set (lp E 2)) := dense_domain a
  have hsym : T.IsFormalAdjoint T := by
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    funext i
    change inner ℂ ((a i : ℂ) • (x : lp E 2) i) ((y : lp E 2) i) = 
      inner ℂ ((x : lp E 2) i) ((a i : ℂ) • (y : lp E 2) i)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hcoord (y : T.adjoint.domain) (i : ι) :
      T.adjoint y i = (a i : ℂ) • (y : lp E 2) i := by
    have h (v : E i) : inner ℂ (T.adjoint y i) v =
        inner ℂ ((a i : ℂ) • (y : lp E 2) i) v := by
      let x : T.domain := ⟨lp.single 2 i v, single_mem a i v⟩
      have hx : T x = lp.single 2 i ((a i : ℂ) • v) := by
        apply Subtype.ext
        funext j
        exact diagonal_single a i v j
      have he := T.adjoint_isFormalAdjoint hT y x
      rw [hx] at he
      change inner ℂ (T.adjoint y) (lp.single 2 i v) =
        inner ℂ (y : lp E 2) (lp.single 2 i ((a i : ℂ) • v)) at he
      rw [lp.inner_single_right, lp.inner_single_right, inner_smul_right] at he
      rw [inner_smul_left, Complex.conj_ofReal]
      exact he
    exact ext_inner_right ℂ h
  refine le_antisymm ?_ (hsym.le_adjoint hT)
  refine ⟨fun y hy => ?_, fun y hy he => ?_⟩
  · change Memℓp (fun i => (a i : ℂ) • y i) 2
    rw [← (funext (hcoord ⟨y, hy⟩))]
    exact lp.memℓp (T.adjoint ⟨y, hy⟩)
  · apply Subtype.ext
    funext i
    rw [hcoord y i]
    exact congrArg (fun v : lp E 2 => (a i : ℂ) • v i) he

theorem invSqrt_mem (b : ι → ℝ) (hb : ∀ i, 0 < b i) (x : lp E 2) :
    x ∈ (diagonal (fun i => (Real.sqrt (b i))⁻¹)).domain ↔
      Summable (fun i => ‖x i‖ ^ 2 / b i) := by
  change Memℓp (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ) • x i) 2 ↔ _
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have he (i : ι) : ‖(((Real.sqrt (b i))⁻¹ : ℝ) : ℂ) • x i‖ ^ (2 : ℝ≥0∞).toReal =
      ‖x i‖ ^ 2 / b i := by
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    inv_pow, Real.sq_sqrt (hb i).le, div_eq_inv_mul]
  rw [funext he]

theorem invSqrt_range (b : ι → ℝ) (hb : ∀ i, 0 < b i) (x : lp E 2) :
    x ∈ (diagonal (fun i => (Real.sqrt (b i))⁻¹)).domain ↔
      ∃ y : lp E 2, ∀ i, x i = (Real.sqrt (b i) : ℂ) • y i := by
  have hn i : (Real.sqrt (b i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hb i)).ne'
  constructor
  · intro h
    refine ⟨diagonal _ ⟨x, h⟩, fun i => ?_⟩
    rw [eval, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ (hn i), one_smul]
  · rintro ⟨y, hy⟩
    change Memℓp (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ) • x i) 2
    have he : (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ) • x i) = ⇑y := by
      funext i
      rw [hy i, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ (hn i), one_smul]
    rw [he]
    exact lp.memℓp y

/-- Every graph pair is a limit of the simultaneous finite coordinate truncations. -/
theorem graph_core [DecidableEq ι] (a : ι → ℝ) (x : (diagonal (E := E) a).domain) :
    Tendsto
      (fun t : Finset ι => ((∑ i ∈ t, lp.single 2 i ((x : lp E 2) i)),
        ∑ i ∈ t, lp.single 2 i (diagonal a x i)))
      atTop (𝓝 ((x : lp E 2), diagonal a x)) :=
  (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (x : lp E 2)).prodMk_nhds
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (diagonal a x))

theorem finite_graph [DecidableEq ι] (a : ι → ℝ) (x : (diagonal (E := E) a).domain)
    (t : Finset ι) :
    ∃ y : (diagonal (E := E) a).domain,
      (y : lp E 2) = ∑ i ∈ t, lp.single 2 i ((x : lp E 2) i) ∧
      diagonal a y = ∑ i ∈ t, lp.single 2 i (diagonal a x i) := by
  let v (i : ι) : (diagonal (E := E) a).domain :=
    ⟨lp.single 2 i ((x : lp E 2) i), single_mem a i _⟩
  refine ⟨∑ i ∈ t, v i, (Submodule.coe_sum _ _ _), ?_⟩
  change (diagonal a).toFun (∑ i ∈ t, v i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Subtype.ext
  funext j
  exact diagonal_single a i ((x : lp E 2) i) j

#print axioms graph_core
#print axioms finite_graph
#print axioms diagonal
#print axioms dense_domain
#print axioms selfAdjoint
#print axioms invSqrt_mem
#print axioms invSqrt_range

end HilbertPolya.Spectral.OperatorDiagonalDomain