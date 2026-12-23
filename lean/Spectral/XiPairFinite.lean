import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card

/-! Finite product bookkeeping for multiplicities. -/
set_option autoImplicit false

namespace HilbertPolya.Spectral.Arithmetic

theorem prod_pow_eq_prod_sigma {ι α : Type*} [CommMonoid α]
    (s : Finset ι) (m : ι → ℕ) (f : ι → α) :
    (∏ i ∈ s, f i ^ m i) =
      ∏ x ∈ s.sigma (fun i => (Finset.univ : Finset (Fin (m i)))), f x.1 := by
  classical
  simp [Finset.prod_sigma, Fintype.card_fin]

#print axioms prod_pow_eq_prod_sigma

end HilbertPolya.Spectral.Arithmetic