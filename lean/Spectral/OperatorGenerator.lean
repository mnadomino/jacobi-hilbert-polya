import Spectral.OperatorBlock
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear

/-! The infinitesimal generator of the quotient group is iG.
The complex linear map G is defined only on the differentiable vectors. -/

noncomputable section

namespace HilbertPolya.Spectral.Translation

variable {K : X} {y z w : Y K}

/-- Graph relation using the real parameter of the actual quotient action. -/
def HasG (y z : Y K) : Prop :=
  HasDerivAt (fun u : ℝ => U K u y) (Complex.I • z) 0

theorem HasG.unique (h : HasG y z) (h' : HasG y w) : z = w :=
  (smul_right_inj Complex.I_ne_zero).mp (HasDerivAt.unique h h')

theorem HasG.add {y' z' : Y K} (h : HasG y z) (h' : HasG y' z') :
    HasG (y + y') (z + z') := by
  unfold HasG at *
  simpa only [map_add, smul_add] using h.fun_add h'

theorem HasG.smul (c : ℂ) (h : HasG y z) : HasG (c • y) (c • z) := by
  unfold HasG at *
  simpa only [map_smul, smul_comm c Complex.I] using h.fun_const_smul c

def domain (K : X) : Submodule ℂ (Y K) where
  carrier := {y | ∃ z, HasG y z}
  zero_mem' := ⟨0, by simpa [HasG] using hasDerivAt_const (0 : ℝ) (0 : Y K)⟩
  add_mem' := by
    rintro y y' ⟨z, h⟩ ⟨z', h'⟩
    exact ⟨_, h.add h'⟩
  smul_mem' := by
    rintro c y ⟨z, h⟩
    exact ⟨_, h.smul c⟩

theorem mem_domain : y ∈ domain K ↔ ∃ z, HasG y z := Iff.rfl

theorem mem_domain_iff : y ∈ domain K ↔ DifferentiableAt ℝ (fun u => U K u y) 0 := by
  rw [mem_domain]
  constructor
  · rintro ⟨z,h⟩
    exact HasDerivAt.differentiableAt h
  · intro h
    refine ⟨Complex.I⁻¹ • deriv (fun u => U K u y) 0, ?_⟩
    rw [HasG, smul_inv_smul₀ Complex.I_ne_zero]
    exact h.hasDerivAt

private def value (y : domain K) : Y K := (mem_domain.mp y.property).choose

private theorem has_value (y : domain K) : HasG y.val (value y) :=
  (mem_domain.mp y.property).choose_spec

def G (K : X) : domain K →ₗ[ℂ] Y K where
  toFun := value
  map_add' x y := (has_value _).unique ((has_value x).add (has_value y))
  map_smul' c y := (has_value _).unique ((has_value y).smul c)

theorem has_G (y : domain K) : HasG y.val (G K y) := has_value y

theorem G_eq_iff (y : domain K) : G K y = z ↔ HasG y.val z :=
  ⟨fun hz => hz ▸ has_G y, fun h => (has_G y).unique h⟩

/-- Covariance on the graph, so this also gives domain preservation. -/
theorem HasG.translate (h : HasG y z) (v : ℝ) : HasG (U K v y) (U K v z) := by
  have hd : HasDerivAt (fun t => U K v (U K t y)) (U K v (Complex.I • z)) 0 :=
    ((U K v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (show HasDerivAt _ _ _ from h)
  simpa only [HasG, U_add, add_comm v, map_smul] using hd

theorem U_mem_domain_iff (v : ℝ) : U K v y ∈ domain K ↔ y ∈ domain K := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_, by simpa only [U_neg] using h.translate (-v)⟩
  · rintro ⟨z,h⟩
    exact ⟨_, h.translate v⟩

theorem G_U (v : ℝ) (y : domain K) :
    G K ⟨U K v y.val, (U_mem_domain_iff v).mpr y.property⟩ = U K v (G K y) :=
  (G_eq_iff _).mpr ((has_G y).translate v)

theorem HasG.orbit (h : HasG y z) (v : ℝ) :
    HasDerivAt (fun t => U K t y) (Complex.I • U K v z) v := by
  have hd : HasDerivAt (fun t => U K t (U K v y)) (Complex.I • U K v z) (v-v) := by
    rw [sub_self]
    exact h.translate v
  simpa only [U_add, sub_add_cancel] using hd.comp_sub_const v v

variable (hK : reflect K = K)

theorem HasG.reflect (h : HasG y z) : HasG (R hK y) (-(R hK z)) := by
  have hd : HasDerivAt (fun t => U K t y) (Complex.I • z) (0-0) := by
    rw [sub_self]
    exact h
  have hu (t : ℝ) : R hK (U K (-t) y) = U K t (R hK y) := by
    simpa only [R_twice, neg_neg] using R_U_R hK (-t) (R hK y)
  have hh : HasDerivAt (fun t => R hK (U K (0-t) y)) (R hK (-(Complex.I • z))) 0 :=
    ((R hK).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_const_sub 0 0)
  simpa only [HasG, zero_sub, hu, map_neg, map_smul, smul_neg] using hh

theorem R_mem_domain_iff : R hK y ∈ domain K ↔ y ∈ domain K := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨_, by simpa only [R_twice] using h.reflect hK⟩
  · rintro ⟨z,h⟩
    exact ⟨_, h.reflect hK⟩

theorem G_R (y : domain K) :
    G K ⟨R hK y.val, (R_mem_domain_iff hK).mpr y.property⟩ = -(R hK (G K y)) :=
  (G_eq_iff _).mpr ((has_G y).reflect hK)

theorem R_G_R (y : domain K) :
    R hK (G K ⟨R hK y.val, (R_mem_domain_iff hK).mpr y.property⟩) = -(G K y) := by
  rw [G_R, map_neg, R_twice]

#check HasG.unique
#print axioms HasG.unique
#check HasG.add
#print axioms HasG.add
#check HasG.smul
#print axioms HasG.smul
#check mem_domain_iff
#print axioms mem_domain_iff
#check G
#print axioms G
#check G_eq_iff
#print axioms G_eq_iff
#check HasG.orbit
#print axioms HasG.orbit
#check U_mem_domain_iff
#print axioms U_mem_domain_iff
#check G_U
#print axioms G_U
#check R_mem_domain_iff
#print axioms R_mem_domain_iff
#check G_R
#print axioms G_R
#check R_G_R
#print axioms R_G_R

end HilbertPolya.Spectral.Translation
