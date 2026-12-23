import Spectral.ChoiceError

/-! The translated midpoint and the coefficient of a single prime. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set
open scoped Classical

def mesh (q J l : ℕ) := Real.log q / cellCount q J l
def trim (q J l : ℕ) := (bandM q J l ^ 7)⁻¹
def mid (q J l : ℕ) (i : Fin (cellCount q J l)) (j : ℤ) :=
  (i.val + 1/2 : ℝ) * mesh q J l + j * Real.log q
def coeff (q J l : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  ∑ i, ∑ j ∈ shifts l, if x ∈ trimmed q J l i j then F (mid q J l i j) else 0
def loss (q J l : ℕ) (L : ℝ) :=
  volume.real (bandDomain q J l) * (L * mesh q J l) +
    (cellCount q J l : ℝ) * (2*l) * (2 * trim q J l)

structure Profile (q J l : ℕ) (F : ℝ → ℝ) (L : ℝ) : Prop where
  pos : 0 ≤ L
  range : ∀ x, 0 ≤ F x ∧ F x ≤ 1
  lip : ∀ x y, |F x - F y| ≤ L * |x-y|
  support : ∀ x, x ∉ bandDomain q J l → F x = 0

theorem Profile.continuous {q J l : ℕ} {F : ℝ → ℝ} {L : ℝ} (h : Profile q J l F L) :
    Continuous F := by
  have hl : LipschitzWith ⟨L,h.pos⟩ F := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq,Real.dist_eq]
    exact h.lip x y
  exact hl.continuous

#print axioms Profile.continuous
end HilbertPolya.Spectral.PrimeBands
