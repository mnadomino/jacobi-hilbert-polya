import Spectral.Refinement

/-! Detection §§6.1–6.2. Expand each trial in ordered pairs of occurrences.
The selected copy of a cell and its copy in the mean remain separate,
even if both give exactly the same interval. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands.Refinement
open MeasureTheory Set
open scoped Classical

/-- A signed coefficient on a closed interval, possibly empty. -/
structure CostPiece where
  left : ℝ
  right : ℝ
  coefficient : ℝ

namespace CostPiece

def value (a : CostPiece) : ℝ → ℝ :=
  (Icc a.left a.right).indicator (fun _ => a.coefficient)

/-- Intersect both intervals with the closed band of radius d. -/
def overlap (d : ℝ) (a b : CostPiece) : ℝ :=
  max (min d (min a.right b.right) - max (-d) (max a.left b.left)) 0

private theorem product (a b : CostPiece) :
    (fun u => a.value u * b.value u) =
      (Icc a.left a.right ∩ Icc b.left b.right).indicator
        (fun _ => a.coefficient * b.coefficient) := by
  funext u
  by_cases ha : u ∈ Icc a.left a.right <;> by_cases hb : u ∈ Icc b.left b.right <;>
    simp [value, indicator, ha, hb]

theorem integral_sq {ι : Type*} [Fintype ι] (d : ℝ) (t : ι → CostPiece) :
    (∫ u in Icc (-d) d, (∑ a, (t a).value u) ^ 2) =
      ∑ a, ∑ b, (t a).coefficient * (t b).coefficient * overlap d (t a) (t b) := by
  have hi (a b : ι) : Integrable (fun u => (t a).value u * (t b).value u)
      (volume.restrict (Icc (-d) d)) := by
    rw [product]
    exact (integrableOn_const measure_Icc_lt_top.ne).indicator
      (measurableSet_Icc.inter measurableSet_Icc)
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum Finset.univ (f := fun a u => ∑ b, (t a).value u * (t b).value u)
    (fun a _ => integrable_finsetSum Finset.univ (fun b _ => hi a b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum Finset.univ (f := fun b u => (t a).value u * (t b).value u)
    (fun b _ => hi a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [product, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Icc),
    Icc_inter_Icc, Icc_inter_Icc, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, mul_comm]
  rfl

end CostPiece

variable {q J l : ℕ}

theorem time_eq (hq : q.Prime) :
    bandTime q J l = (2 * (J : ℝ) + 100) * l * Real.log q := by
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  unfold bandTime bandM
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  push_cast
  ring

/-- Use the single clipped integral in §6.2 for each exact mean weight. -/
theorem sample_eq (r : Fin (cellCount q J l)) (k : ℤ) :
    let x := mid q J l r k
    let v := Normal.variance q J l
    let R := Normal.radius q l
    samples q J (distributed q (Normal.law q J)) l r k =
      (∫ u in Normal.clip R (x - Real.log q)..Normal.clip R x, Normal.shape v u) /
        Normal.mass v R :=
  Normal.diff _ _ _ _

def shiftedPiece (q J l : ℕ) (r : Fin (cellCount q J l)) (k : ℤ) (n : ℕ)
    (c : ℝ) : CostPiece :=
  let T := (2 * (J : ℝ) + 100) * l * Real.log q
  let offset := k * Real.log q
  ⟨r.val * mesh q J l + offset + trim q J l + T - Real.log n,
    ((r.val : ℝ) + 1) * mesh q J l + offset - trim q J l + T - Real.log n, c⟩

private theorem sum_shifted (hq : q.Prime) (r : Fin (cellCount q J l)) (k : ℤ)
    (c u : ℝ) :
    (∑ n : ↥(primes q J l), (shiftedPiece q J l r k n (c * weight n)).value u) =
      c * h q J l r k u := by
  rw [Finset.sum_coe_sort (primes q J l)
    (fun n => (shiftedPiece q J l r k n (c * weight n)).value u), h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he : u ∈ Icc (shiftedPiece q J l r k n (c * weight n)).left
        (shiftedPiece q J l r k n (c * weight n)).right ↔
      Real.log n - bandTime q J l + u ∈ trimmed q J l r k := by
    simp only [shiftedPiece, trimmed, mesh, trim, time_eq hq, mem_Icc]
    constructor <;> intro h' <;> constructor <;> linarith only [h'.1, h'.2]
  by_cases hu : Real.log n - bandTime q J l + u ∈ trimmed q J l r k
  · rw [CostPiece.value, indicator_of_mem (he.mpr hu), ite_eq_left hu]
    rfl
  · rw [CostPiece.value, indicator_of_notMem (mt he.mp hu), ite_eq_right hu, mul_zero]

/-- The first none is the current row, the second none its chosen copy.
Each some in the second slot indexes one term of the subtracted mean. -/
abbrev Occurrence (q J l : ℕ) (i : Fin (cellCount q J l)) :=
  Option (Fin i.val) × Option ↥(shifts l) × ↥(primes q J l)

def rowPiece (q J l : ℕ) (r : Fin (cellCount q J l)) (s : ↥(shifts l))
    (k : Option ↥(shifts l)) (n : ↥(primes q J l)) : CostPiece :=
  match k with
  | none => shiftedPiece q J l r s n (weight n)
  | some a =>
    let w := samples q J (distributed q (Normal.law q J)) l
    shiftedPiece q J l r a n (-(w r a) * weight n)

private theorem sum_row (hq : q.Prime) (r : Fin (cellCount q J l)) (s : ↥(shifts l))
    (u : ℝ) :
    let w := samples q J (distributed q (Normal.law q J)) l
    (∑ k, ∑ n, (rowPiece q J l r s k n).value u) =
      h q J l r s u - rowMean q J l w r u := by
  dsimp only
  rw [Fintype.sum_option, sub_eq_add_neg]
  congr 1
  · simpa only [one_mul, rowPiece] using sum_shifted hq r s 1 u
  · simp only [rowPiece, sum_shifted hq]
    simp only [neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_coe_sort (shifts l) (fun k =>
      samples q J (distributed q (Normal.law q J)) l r k * h q J l r k u))

def trialPiece (q J l : ℕ) (i : Fin (cellCount q J l)) (p : Prefix l i)
    (j : ↥(shifts l)) (a : Occurrence q J l i) : CostPiece :=
  match a.1 with
  | none => rowPiece q J l i j a.2.1 a.2.2
  | some r => rowPiece q J l ⟨r.val, r.isLt.trans i.isLt⟩ (p r) a.2.1 a.2.2

/-- The integral in the refinement specification at any supplied history.
The sum includes all ordered pairs and all shifts, even of weight zero. -/
theorem cost_eq_sum (hq : q.Prime) (i : Fin (cellCount q J l)) (p : Prefix l i)
    (j : ↥(shifts l)) :
    let t := trialPiece q J l i p j
    cost q J l i p j = ∑ a, ∑ b, (t a).coefficient * (t b).coefficient *
      CostPiece.overlap (l * Real.log q) (t a) (t b) := by
  dsimp only [cost]
  rw [← CostPiece.integral_sq, bandDomain_eq hq]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, trialPiece, sum_row hq]
  rw [add_comm]
  congr 2
  symm
  refine Fintype.sum_of_injective
    (fun r : Fin i.val => (⟨r.val, r.isLt.trans i.isLt⟩ : Fin (cellCount q J l)))
    (fun _ _ e => Fin.ext (congrArg (@Fin.val (cellCount q J l)) e)) _ _ ?_ ?_
  · intro r hr
    exact dite_eq_right (fun hlt => hr ⟨⟨r.val, hlt⟩, rfl⟩)
  · intro r
    rw [dite_eq_left r.isLt]

#check CostPiece.integral_sq
#check time_eq
#check sample_eq
#check cost_eq_sum
#print axioms CostPiece.integral_sq
#print axioms time_eq
#print axioms sample_eq
#print axioms cost_eq_sum

end HilbertPolya.Spectral.PrimeBands.Refinement
