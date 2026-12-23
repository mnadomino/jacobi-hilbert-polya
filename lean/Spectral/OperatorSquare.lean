import Spectral.OperatorResolvent
import Spectral.OperatorKernel

/-! The inverse of G² + 4 on the translation quotient. The inverse is
defined everywhere. The polynomial in G acts only on its iterated domain. -/

set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation

section General

variable {K : X}

/-- A vector of Dom G whose generator value belongs to Dom G. -/
def squareDomain (K : X) : Submodule ℂ (domain K) := (domain K).comap (G K)

theorem mem_squareDomain (x : domain K) : x ∈ squareDomain K ↔ G K x ∈ domain K := Iff.rfl

def G2 (K : X) : squareDomain K →ₗ[ℂ] Y K :=
  (G K).comp (((G K).comp (squareDomain K).subtype).codRestrict (domain K)
    (fun x => x.property))

theorem G2_apply (x : squareDomain K) :
    G2 K x = G K ⟨G K x.val, x.property⟩ := rfl

def shiftedSquare (K : X) : squareDomain K →ₗ[ℂ] Y K :=
  G2 K + (4 : ℂ) • ((domain K).subtype.comp (squareDomain K).subtype)

theorem shiftedSquare_apply (x : squareDomain K) :
    shiftedSquare K x = G2 K x + (4 : ℂ) • x.val.val := rfl

private theorem upperTwo : 1 < (2 * Complex.I).im := by norm_num
private theorem lowerTwo : (-(2 * Complex.I)).im < -1 := by norm_num

private theorem two_sq : (2 * Complex.I) * (2 * Complex.I) = -4 := by
  rw [mul_mul_mul_comm, Complex.I_mul_I]
  norm_num

/-- The order of application is first the lower and then the upper resolvent. -/
def shiftedInv (hK : reflect K = K) : Y K →L[ℂ] Y K :=
  D K (2 * Complex.I) upperTwo ∘L DLower hK (-(2 * Complex.I)) lowerTwo

variable (hK : reflect K = K)

theorem shiftedInv_apply (y : Y K) :
    shiftedInv hK y = D K (2 * Complex.I) upperTwo
      (DLower hK (-(2 * Complex.I)) lowerTwo y) := rfl

/-- The intermediate vector is the first generator value. -/
theorem shiftedInv_graph (y : Y K) :
    ∃ z, HasG (shiftedInv hK y) z ∧ HasG z (y - (4 : ℂ) • shiftedInv hK y) := by
  let b := DLower hK _ lowerTwo y
  have hu : HasG (shiftedInv hK y) (b + (2 * Complex.I) • shiftedInv hK y) :=
    hasG_D upperTwo b
  have hl : HasG b (y + (-(2 * Complex.I)) • b) := hasG_DLower hK lowerTwo y
  refine ⟨_, hu, ?_⟩
  have h := hl.add (hu.smul (2 * Complex.I))
  rw [smul_add, smul_smul, two_sq, neg_smul, neg_smul] at h
  convert h using 1
  abel

theorem lower_of_hasG (hK : reflect K = K) {x z : Y K} (h : HasG x z)
    {w : ℂ} (hw : w.im < -1) :
    DLower hK w hw (z - w • x) = x := by
  let u : domain K := ⟨x, mem_domain.mpr ⟨z,h⟩⟩
  have he : G K u = z := (G_eq_iff _).mpr h
  simpa only [he] using DLower_G hK hw u

theorem shiftedInv_left_graph {x z t : Y K} (h : HasG x z) (g : HasG z t) :
    shiftedInv hK (t + (4 : ℂ) • x) = x := by
  have h' := g.add (h.smul (-(2 * Complex.I)))
  have he := lower_of_hasG hK h' lowerTwo
  rw [neg_smul, neg_smul, neg_smul, smul_add, smul_neg, smul_smul, two_sq, neg_smul] at he
  have hb : DLower hK _ lowerTwo (t + (4 : ℂ) • x) = z - (2 * Complex.I) • x := by
    rw [sub_eq_add_neg]
    refine Eq.trans ?_ he
    congr 1
    abel
  rw [shiftedInv_apply, hb, h.laplace upperTwo]

/-- Bundle the inverse value with both domain proofs. -/
def shiftedLift (hK : reflect K = K) (y : Y K) : squareDomain K := by
  let x : domain K := ⟨shiftedInv hK y, D_mem_domain upperTwo _⟩
  refine ⟨x, (mem_squareDomain x).mpr ?_⟩
  obtain ⟨z,h,g⟩ := shiftedInv_graph hK y
  rw [show G K x = z from (G_eq_iff _).mpr h]
  exact mem_domain.mpr ⟨_,g⟩

theorem shiftedLift_val (y : Y K) : (shiftedLift hK y).val.val = shiftedInv hK y := rfl

theorem shiftedSquare_inv (y : Y K) : shiftedSquare K (shiftedLift hK y) = y := by
  obtain ⟨z,h,g⟩ := shiftedInv_graph hK y
  have he : G K (shiftedLift hK y).val = z := (G_eq_iff _).mpr h
  have ht : G2 K (shiftedLift hK y) = y - (4 : ℂ) • shiftedInv hK y := by
    rw [G2_apply, G_eq_iff]
    change HasG (G K (shiftedLift hK y).val) _
    rwa [he]
  rw [shiftedSquare_apply, ht, shiftedLift_val, sub_add_cancel]

theorem shiftedInv_square (x : squareDomain K) :
    shiftedInv hK (shiftedSquare K x) = x.val.val :=
  shiftedInv_left_graph hK (has_G x.val) (has_G ⟨G K x.val, x.property⟩)

theorem shiftedInv_injective : Function.Injective (shiftedInv hK) := by
  intro a b h
  have he : shiftedLift hK a = shiftedLift hK b := Subtype.ext (Subtype.ext h)
  exact (shiftedSquare_inv hK a).symm.trans
    ((congrArg (shiftedSquare K) he).trans (shiftedSquare_inv hK b))

include hK in
theorem shiftedSquare_bijective : Function.Bijective (shiftedSquare K) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact (shiftedInv_square hK a).symm.trans
      ((congrArg (shiftedInv hK) h).trans (shiftedInv_square hK b))
  · exact fun y => ⟨shiftedLift hK y, shiftedSquare_inv hK y⟩

theorem range_shiftedInv :
    Set.range (shiftedInv hK) = Set.range (fun x : squareDomain K => x.val.val) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨shiftedLift hK x, rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_, shiftedInv_square hK x⟩

theorem shiftedInv_reflect (y : Y K) :
    shiftedInv hK (R hK y) = R hK (shiftedInv hK y) := by
  obtain ⟨z,h,g⟩ := shiftedInv_graph hK y
  have ht := (g.reflect hK).smul (-1)
  simp only [neg_smul, one_smul, neg_neg, map_sub, map_smul] at ht
  simpa only [sub_add_cancel] using shiftedInv_left_graph hK (h.reflect hK) ht

theorem shiftedInv_even {y : Y K} (hy : y ∈ evenPart hK) :
    shiftedInv hK y ∈ evenPart hK := by
  rw [mem_evenPart, ← shiftedInv_reflect, (mem_evenPart hK y).mp hy]

/-- The mixed resolvent identity improves the product bound by a factor of two. -/
theorem shiftedInv_difference :
    D K _ upperTwo - DLower hK _ lowerTwo = (4 * Complex.I) • shiftedInv hK := by
  apply ContinuousLinearMap.ext
  intro y
  have h := (hasG_DLower hK lowerTwo y).laplace upperTwo
  rw [map_sub, map_add, map_smul, map_smul] at h
  change D K _ upperTwo y - DLower hK _ lowerTwo y =
    (4 * Complex.I) • D K _ upperTwo (DLower hK _ lowerTwo y)
  refine (congrArg (D K _ upperTwo y - ·) h.symm).trans ?_
  rw [show 4 * Complex.I = 2 * Complex.I + 2 * Complex.I by ring, add_smul, neg_smul]
  abel

theorem norm_shiftedInv : ‖shiftedInv hK‖ ≤ 1/2 := by
  have h := (norm_sub_le (D K _ upperTwo) (DLower hK _ lowerTwo)).trans
    (add_le_add (norm_D K upperTwo) (norm_DLower hK lowerTwo))
  rw [shiftedInv_difference] at h
  norm_num at h
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  have hy := ((4 * Complex.I) • shiftedInv hK).le_of_opNorm_le h y
  rw [smul_apply, norm_smul, norm_mul] at hy
  norm_num at hy
  linarith

/-- Removing the shift requires control of this bounded map at zero. -/
def correction (hK : reflect K = K) : Y K →L[ℂ] Y K :=
  ContinuousLinearMap.id ℂ (Y K) - (4 : ℂ) • shiftedInv hK

theorem G2_shiftedLift (y : Y K) : G2 K (shiftedLift hK y) = correction hK y := by
  have h := shiftedSquare_inv hK y
  rw [shiftedSquare_apply, shiftedLift_val] at h
  exact eq_sub_of_add_eq h

theorem correction_shiftedSquare (x : squareDomain K) :
    correction hK (shiftedSquare K x) = G2 K x := by
  change shiftedSquare K x - (4 : ℂ) • shiftedInv hK (shiftedSquare K x) = _
  rw [shiftedInv_square, shiftedSquare_apply, add_sub_cancel_right]

theorem G2_bijective_iff :
    Function.Bijective (G2 K) ↔ Function.Bijective (correction hK) := by
  have h : (G2 K : squareDomain K → Y K) = correction hK ∘ shiftedSquare K :=
    funext fun x => (correction_shiftedSquare hK x).symm
  rw [h]
  exact Function.Bijective.of_comp_iff _ (shiftedSquare_bijective hK)

/-! The manuscript needs G⁻². The following data are an explicit extra
input. No instance is asserted for any generating vector. -/

structure CorrectionInverse (hK : reflect K = K) where
  inv : Y K →L[ℂ] Y K
  left : Function.LeftInverse inv (correction hK)
  right : Function.RightInverse inv (correction hK)

namespace CorrectionInverse

variable {hK : reflect K = K} (L : CorrectionInverse hK)

/-- Conditional bounded inverse at zero for the square. -/
def inverseSquare : Y K →L[ℂ] Y K := shiftedInv hK ∘L L.inv

theorem inverseSquare_right (y : Y K) :
    ∃ x : squareDomain K, x.val.val = L.inverseSquare y ∧ G2 K x = y :=
  ⟨shiftedLift hK (L.inv y), rfl, (G2_shiftedLift hK (L.inv y)).trans (L.right y)⟩

theorem inverseSquare_left (x : squareDomain K) :
    L.inverseSquare (G2 K x) = x.val.val := by
  change shiftedInv hK (L.inv (G2 K x)) = _
  rw [← correction_shiftedSquare hK, L.left _, shiftedInv_square]

theorem inverseSquare_reflect (y : Y K) :
    L.inverseSquare (R hK y) = R hK (L.inverseSquare y) := by
  have hc (u : Y K) : correction hK (R hK u) = R hK (correction hK u) := by
    change R hK u - (4 : ℂ) • shiftedInv hK (R hK u) =
      R hK (u - (4 : ℂ) • shiftedInv hK u)
    rw [shiftedInv_reflect, map_sub, map_smul]
  have he : L.inv (R hK y) = R hK (L.inv y) := by
    apply L.left.injective
    rw [L.right _, hc, L.right _]
  change shiftedInv hK (L.inv (R hK y)) = R hK (shiftedInv hK (L.inv y))
  rw [he, shiftedInv_reflect]

/-- The even restriction used in the operator chapter, conditional only
on the bounded correction inverse. No convolution identity is asserted. -/
def evenInverseSquare : evenPart hK →L[ℂ] evenPart hK :=
  L.inverseSquare.restrict fun y hy => by
    rw [mem_evenPart, ← L.inverseSquare_reflect, (mem_evenPart hK y).mp hy]

theorem evenInverseSquare_apply (y : evenPart hK) :
    (L.evenInverseSquare y).val = L.inverseSquare y.val := rfl

end CorrectionInverse

end General

namespace Theta

def shiftedSquareInv : Y K →L[ℂ] Y K := shiftedInv reflect_K

theorem shiftedSquareInv_spec :
    ‖shiftedSquareInv‖ ≤ 1/2 ∧ Function.Injective shiftedSquareInv ∧
    (∀ y : Y K, ∃ x : squareDomain K, x.val.val = shiftedSquareInv y ∧ shiftedSquare K x = y) ∧
    (∀ x : squareDomain K, shiftedSquareInv (shiftedSquare K x) = x.val.val) :=
  ⟨norm_shiftedInv reflect_K, shiftedInv_injective reflect_K,
    fun y => ⟨shiftedLift reflect_K y, rfl, shiftedSquare_inv reflect_K y⟩,
    shiftedInv_square reflect_K⟩

/-- The specialization still has the correction inverse as an input. -/
theorem evenInverseSquare_spec (L : CorrectionInverse reflect_K) :
    (∀ y : evenPart reflect_K, ∃ x : squareDomain K,
      x.val.val = (L.evenInverseSquare y).val ∧ G2 K x = y.val) ∧
    (∀ (x : squareDomain K) (hx : G2 K x ∈ evenPart reflect_K),
      (L.evenInverseSquare ⟨G2 K x, hx⟩).val = x.val.val) :=
  ⟨fun y => L.inverseSquare_right y.val, fun x _ => L.inverseSquare_left x⟩

end Theta

#check squareDomain
#print axioms squareDomain
#check mem_squareDomain
#print axioms mem_squareDomain
#check G2
#print axioms G2
#check G2_apply
#print axioms G2_apply
#check shiftedSquare
#print axioms shiftedSquare
#check shiftedSquare_apply
#print axioms shiftedSquare_apply
#check shiftedInv
#print axioms shiftedInv
#check shiftedInv_apply
#print axioms shiftedInv_apply
#check shiftedInv_graph
#print axioms shiftedInv_graph
#check lower_of_hasG
#print axioms lower_of_hasG
#check shiftedInv_left_graph
#print axioms shiftedInv_left_graph
#check shiftedLift
#print axioms shiftedLift
#check shiftedLift_val
#print axioms shiftedLift_val
#check shiftedSquare_inv
#print axioms shiftedSquare_inv
#check shiftedInv_square
#print axioms shiftedInv_square
#check shiftedInv_injective
#print axioms shiftedInv_injective
#check shiftedSquare_bijective
#print axioms shiftedSquare_bijective
#check range_shiftedInv
#print axioms range_shiftedInv
#check shiftedInv_reflect
#print axioms shiftedInv_reflect
#check shiftedInv_even
#print axioms shiftedInv_even
#check shiftedInv_difference
#print axioms shiftedInv_difference
#check norm_shiftedInv
#print axioms norm_shiftedInv
#check correction
#print axioms correction
#check G2_shiftedLift
#print axioms G2_shiftedLift
#check correction_shiftedSquare
#print axioms correction_shiftedSquare
#check G2_bijective_iff
#print axioms G2_bijective_iff
#check CorrectionInverse
#print axioms CorrectionInverse
#check CorrectionInverse.inverseSquare
#print axioms CorrectionInverse.inverseSquare
#check CorrectionInverse.inverseSquare_right
#print axioms CorrectionInverse.inverseSquare_right
#check CorrectionInverse.inverseSquare_left
#print axioms CorrectionInverse.inverseSquare_left
#check CorrectionInverse.inverseSquare_reflect
#print axioms CorrectionInverse.inverseSquare_reflect
#check CorrectionInverse.evenInverseSquare
#print axioms CorrectionInverse.evenInverseSquare
#check CorrectionInverse.evenInverseSquare_apply
#print axioms CorrectionInverse.evenInverseSquare_apply
#check Theta.shiftedSquareInv
#print axioms Theta.shiftedSquareInv
#check Theta.shiftedSquareInv_spec
#print axioms Theta.shiftedSquareInv_spec
#check Theta.evenInverseSquare_spec
#print axioms Theta.evenInverseSquare_spec

end HilbertPolya.Spectral.Translation
