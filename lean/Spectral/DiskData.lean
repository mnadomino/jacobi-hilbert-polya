import Spectral.ArithmeticDetection

/-! Finite divisors and the right edge of the symmetric rectangle. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic
open scoped Classical

def roots (R : ℝ) : Finset XiZeros :=
  ((XiZeros_finite_inter (isCompact_closedBall (0:ℂ) (4*R))).preimage
    (f := fun z : XiZeros => z.val) Subtype.val_injective.injOn).toFinset

@[simp] theorem mem_roots (z : XiZeros) (R : ℝ) : z ∈ roots R ↔ ‖z.val‖ ≤ 4*R := by
  simp [roots,Metric.mem_closedBall]

def massR (R : ℝ) := ∑ z ∈ roots R, (XiOrder z:ℝ)

def removed (R : ℝ) (w : ℂ) := ∏ z ∈ roots R, (w - coord z)^XiOrder z

def principal (R : ℝ) (w : ℂ) :=
  ∑ z ∈ roots R, (XiOrder z:ℂ) * (1/(w - coord z))

def poleAt (f : ℝ → ℝ) (z : XiZeros) (t : ℝ) :=
  lineTest f t * (1/(line t - coord z))

def flip (z : XiZeros) : XiZeros := ⟨-z.val,(XiZeros_neg _ z.property).1⟩

@[simp] theorem flip_flip (z : XiZeros) : flip (flip z) = z := Subtype.ext (neg_neg _)
@[simp] theorem flip_coord (z : XiZeros) : coord (flip z) = 1 - coord z := by
  change coord (-z.val) = _
  unfold coord
  ring

@[simp] theorem flip_order (z : XiZeros) : XiOrder (flip z) = XiOrder z := XiOrder_neg _

@[simp] theorem flip_mem (z : XiZeros) (R : ℝ) : flip z ∈ roots R ↔ z ∈ roots R := by
  rw [mem_roots,mem_roots]
  change ‖-z.val‖ ≤ _ ↔ _
  rw [norm_neg]

theorem coord_strip (z : XiZeros) : 0 ≤ (coord z).re ∧ (coord z).re ≤ 1 := by
  obtain ⟨l,u⟩ := abs_le.mp (Xi_strip z z.property)
  norm_num [coord,Complex.div_re]
  constructor <;> linarith

theorem param_norm (w : ℂ) : ‖parameter w‖ ≤ ‖w‖ + 1/2 := by
  rw [parameter,norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact (norm_sub_le _ _).trans (by norm_num [norm_div])

theorem coord_norm (z : XiZeros) : ‖coord z‖ ≤ 1/2 + ‖z.val‖ :=
  (norm_add_le _ _).trans (by norm_num [norm_div])

#print axioms mem_roots
#print axioms coord_strip
end HilbertPolya.Spectral.PrimeBands
