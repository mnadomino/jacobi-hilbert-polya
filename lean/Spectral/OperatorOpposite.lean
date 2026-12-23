import Spectral.OperatorLower

/-! Reflection of the actual quotient's opposite root spaces. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorOpposite
open OperatorRoots OperatorLower

abbrev rho : Space →L[ℂ] Space := R Theta.reflect_K

@[simp]
theorem rho_twice (x : Space) : rho (rho x) = x := R_twice Theta.reflect_K x

theorem shifted_reflect (s : ℂ) (x : domain Theta.K) :
    shift (-s) ⟨rho x.val,(R_mem_domain_iff Theta.reflect_K).mpr x.property⟩ =
      -(rho (shift s x)) := by
  change G Theta.K ⟨rho x.val,(R_mem_domain_iff Theta.reflect_K).mpr x.property⟩ -
    (-s) • rho x.val = -(rho (G Theta.K x-s • x.val))
  rw [G_R,map_sub,map_smul,neg_smul]
  abel

theorem reflect_mem_rootAt {s : ℂ} {n : ℕ} {x : Space}
    (hx : x ∈ rootAt s n) : rho x ∈ rootAt (-s) n := by
  induction n generalizing x with
  | zero =>
    have e : x = 0 := (mem_rootAt_iff s 0 x).mp hx
    apply (mem_rootAt_iff (-s) 0 _).mpr
    change rho x = 0
    rw [e,map_zero]
  | succ n ih =>
    obtain ⟨hy,hs⟩ := (mem_rootAt_succ _ _ _).mp hx
    let y : domain Theta.K := ⟨x,hy⟩
    refine (mem_rootAt_succ _ _ _).mpr
      ⟨(R_mem_domain_iff Theta.reflect_K).mpr y.property,?_⟩
    exact (shifted_reflect s y).symm ▸ (rootAt (-s) n).neg_mem (ih hs)

theorem reflect_rootAt_iff (s : ℂ) (n : ℕ) (x : Space) :
    rho x ∈ rootAt (-s) n ↔ x ∈ rootAt s n := by
  constructor
  · intro h
    simpa only [rho_twice,neg_neg] using reflect_mem_rootAt h
  · exact reflect_mem_rootAt

theorem reflect_rootSpace_iff (s : ℂ) (x : Space) :
    rho x ∈ rootSpace (-s) ↔ x ∈ rootSpace s := by
  rw [mem_rootSpace_iff,mem_rootSpace_iff]
  refine exists_congr fun n => ?_
  rw [← mem_rootAt_iff,← mem_rootAt_iff,reflect_rootAt_iff]

private def restrictReflection (P Q : Submodule ℂ Space)
    (h : ∀ x, rho x ∈ Q ↔ x ∈ P) : P ≃ₗᵢ[ℂ] Q where
  toFun x := ⟨rho x.val,(h x.val).mpr x.property⟩
  invFun y := ⟨rho y.val,(h (rho y.val)).mp (by simpa only [rho_twice] using y.property)⟩
  left_inv x := Subtype.ext (rho_twice x.val)
  right_inv y := Subtype.ext (rho_twice y.val)
  map_add' x y := Subtype.ext (map_add rho x.val y.val)
  map_smul' c x := Subtype.ext (map_smul rho c x.val)
  norm_map' x := norm_R Theta.reflect_K x.val

/-- Reflection on each finite shifted-power kernel. -/
def rootAtReflection (s : ℂ) (n : ℕ) : rootAt s n ≃ₗᵢ[ℂ] rootAt (-s) n :=
  restrictReflection _ _ (reflect_rootAt_iff s n)

/-- Reflection on the full algebraic generalized eigenspaces. -/
def rootReflection (s : ℂ) : rootSpace s ≃ₗᵢ[ℂ] rootSpace (-s) :=
  restrictReflection _ _ (reflect_rootSpace_iff s)

@[simp]
theorem rootReflection_val (s : ℂ) (x : rootSpace s) :
    (rootReflection s x).val = rho x.val := rfl

theorem rootAt_finrank_eq (s : ℂ) (n : ℕ) :
    Module.finrank ℂ (rootAt s n) = Module.finrank ℂ (rootAt (-s) n) :=
  (rootAtReflection s n).toLinearEquiv.finrank_eq

theorem rootSpace_finrank_eq (s : ℂ) :
    Module.finrank ℂ (rootSpace s) = Module.finrank ℂ (rootSpace (-s)) :=
  (rootReflection s).toLinearEquiv.finrank_eq

/-- Least annihilating order, including the zeroth order of the zero vector. -/
def ExactLength (s : ℂ) (x : Space) (n : ℕ) : Prop :=
  x ∈ rootAt s n ∧ ∀ m < n, x ∉ rootAt s m

theorem exactLength_iff (s : ℂ) (x : Space) (n : ℕ) :
    ExactLength (-s) (rho x) n ↔ ExactLength s x n := by
  simp only [ExactLength,reflect_rootAt_iff]

theorem root_domain (s : ℂ) (x : rootSpace s) : x.val ∈ domain Theta.K := by
  obtain ⟨n,hn⟩ := (mem_rootSpace_iff s x.val).mp x.property
  cases n with
  | zero =>
    change x.val = 0 at hn
    rw [hn]
    exact (domain Theta.K).zero_mem
  | succ n => exact hn.choose

private theorem rootShift_val' (s : ℂ) (x : rootSpace s) :
    (rootShift s x).val = shift s ⟨x.val,root_domain s x⟩ := rfl

theorem rootShift_intertwine (s : ℂ) (x : rootSpace s) :
    rootShift (-s) (rootReflection s x) = -(rootReflection s (rootShift s x)) := by
  apply Subtype.ext
  change shift (-s) ⟨rho x.val,(R_mem_domain_iff Theta.reflect_K).mpr (root_domain s x)⟩ =
    -(rho (shift s ⟨x.val,root_domain s x⟩))
  exact shifted_reflect s ⟨x.val,root_domain s x⟩

/-- The generator restricted to its invariant generalized eigenspace. -/
def onRoot (s : ℂ) : rootSpace s →ₗ[ℂ] rootSpace s :=
  rootShift s + s • LinearMap.id

theorem onRoot_val (s : ℂ) (x : rootSpace s) :
    (onRoot s x).val = G Theta.K ⟨x.val,root_domain s x⟩ := by
  change (rootShift s x).val+s • x.val = _
  rw [rootShift_val']
  change G Theta.K ⟨x.val,root_domain s x⟩ - s • x.val + s • x.val = _
  abel

theorem onRoot_intertwine (s : ℂ) (x : rootSpace s) :
    onRoot (-s) (rootReflection s x) = -(rootReflection s (onRoot s x)) := by
  change rootShift (-s) (rootReflection s x) + (-s) • rootReflection s x =
    -(rootReflection s (rootShift s x + s • x))
  rw [rootShift_intertwine,map_add,map_smul,neg_smul s (rootReflection s x),neg_add]

theorem onRoot_square_intertwine (s : ℂ) (x : rootSpace s) :
    onRoot (-s) (onRoot (-s) (rootReflection s x)) =
      rootReflection s (onRoot s (onRoot s x)) := by
  rw [onRoot_intertwine,map_neg,onRoot_intertwine,neg_neg]

#check shifted_reflect
#check reflect_rootAt_iff
#check reflect_rootSpace_iff
#check rootAtReflection
#check rootReflection
#check rootAt_finrank_eq
#check rootSpace_finrank_eq
#check exactLength_iff
#check onRoot_val
#check rootShift_intertwine
#check onRoot_intertwine
#check onRoot_square_intertwine
#print axioms shifted_reflect
#print axioms reflect_rootAt_iff
#print axioms reflect_rootSpace_iff
#print axioms rootAtReflection
#print axioms rootReflection
#print axioms rootAt_finrank_eq
#print axioms rootSpace_finrank_eq
#print axioms exactLength_iff
#print axioms onRoot_val
#print axioms rootShift_intertwine
#print axioms onRoot_intertwine
#print axioms onRoot_square_intertwine

end HilbertPolya.Spectral.Translation.OperatorOpposite
