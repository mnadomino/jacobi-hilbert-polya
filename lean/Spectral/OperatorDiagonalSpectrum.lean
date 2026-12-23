import Spectral.OperatorDiagonalDomain

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.OperatorDiagonalSpectrum

open OperatorDiagonalDomain

variable {ι : Type*} {E : ι → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]

/-- The eigenspace of a partially defined operator lies inside its domain. -/
def eigenspace (a : ι → ℝ) (z : ℂ) : Submodule ℂ (diagonal (E := E) a).domain :=
  LinearMap.ker ((diagonal a).toFun - z • (diagonal a).domain.subtype)

theorem mem_eigenspace (a : ι → ℝ) (z : ℂ) (x : (diagonal (E := E) a).domain) :
    x ∈ eigenspace a z ↔ ∀ i, ((a i : ℂ) - z) • (x : lp E 2) i = 0 := by
  change diagonal a x - z • (x : lp E 2) = 0 ↔ _
  constructor
  · intro h i
    have hp := congrArg (fun v : lp E 2 => v i) h
    simpa only [sub_smul, lp.coeFn_sub, Pi.sub_apply, eval, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_zero, Pi.zero_apply] using hp
  · intro h
    apply Subtype.ext
    funext i
    show (a i : ℂ) • (x : lp E 2) i - z • (x : lp E 2) i = 0
    rw [← sub_smul]
    exact h i

theorem support (a : ι → ℝ) (z : ℂ) (x : eigenspace (E := E) a z)
    (i : ι) (hi : (a i : ℂ) ≠ z) : (x.val.val : lp E 2) i = 0 :=
  (smul_eq_zero.mp ((mem_eigenspace a z x.val).mp x.property i)).resolve_left (sub_ne_zero.mpr hi)

theorem exists_coefficient (a : ι → ℝ) (z : ℂ) (x : eigenspace (E := E) a z) (hx : x ≠ 0) :
    ∃ i, (a i : ℂ) = z ∧ (x.val.val : lp E 2) i ≠ 0 := by
  classical
  by_contra! h
  apply hx
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change (x.val.val : lp E 2) i = 0
  by_cases hi : (a i : ℂ) = z
  · exact h i hi
  · exact support a z x i hi

/-- A simple coefficient fiber retains the full multiplicity of its block. -/
def singleEquiv [DecidableEq ι] (a : ι → ℝ) (i : ι)
    (h : ∀ j, (a j : ℂ) = (a i : ℂ) → j = i) :
    eigenspace (E := E) a (a i : ℂ) ≃ₗ[ℂ] E i where
  toFun x := (x.val.val : lp E 2) i
  invFun v := ⟨⟨lp.single 2 i v, single_mem a i v⟩, (mem_eigenspace a _ _).2 (fun j => by
    by_cases hj : j = i
    · subst j
      simp
    · change ((a j : ℂ) - (a i : ℂ)) • lp.single 2 i v j = 0
      rw [lp.single_apply_ne _ _ _ hj, smul_zero])⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change lp.single 2 i ((x.val.val : lp E 2) i) j = (x.val.val : lp E 2) j
    by_cases hj : j = i
    · subst j
      exact lp.single_apply_self _ _ _
    · rw [lp.single_apply_ne _ _ _ hj, support a _ _ j (fun he => hj (h j he))]
  right_inv v := lp.single_apply_self _ _ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

#print axioms mem_eigenspace
#print axioms exists_coefficient
#print axioms singleEquiv

end HilbertPolya.Spectral.OperatorDiagonalSpectrum