import Spectral.DiskLaplace

/-! Recover the order-weighted sum on a finite disk from the principal parts.
The involution only reindexes the negative half-line. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Arithmetic Filter Topology

private def diskPiece (f : ℝ → ℝ) (z : XiZeros) (x : ℝ) : ℂ :=
  f x * Complex.exp (x * (Complex.I * z.val))

private theorem disk_piece_eq (f : ℝ → ℝ) (z : XiZeros) (x : ℝ) :
    pairInput f x * Complex.exp (-(2 - coord z) * x) =
      diskPiece f z x + diskPiece f (flip z) (-x) := by
  have e : 3/2 * (x:ℂ) + -(2 - coord z) * x = x * (Complex.I * z.val) := by
    rw [coord]
    ring
  rw [pairInput, mul_assoc, ← Complex.exp_add, e, add_mul, diskPiece, diskPiece,
    Complex.ofReal_neg, show (flip z).val = -z.val from rfl, mul_neg, neg_mul, mul_neg,
    neg_neg]

variable {q J : ℕ} {T : ℝ}

private theorem disk_pole (hq : q.Prime) (hT : 0 < T) (J : ℕ) (δ : ℝ) (z : XiZeros) :
    let f := test q J T (T+δ)
    Integrable (poleAt f z) ∧ lineIntegral (poleAt f z) =
      (∫ x in Set.Ioi (0:ℝ), diskPiece f z x) +
      ∫ x in Set.Iic (0:ℝ), diskPiece f (flip z) x := by
  intro f
  have ha : 0 < (2 - coord z).re := by
    rw [Complex.sub_re, Complex.re_ofNat]
    linarith [(coord_strip z).2]
  have he : poleAt f z = fun t => lineTest f t * (1 / (2 - coord z + Complex.I*t)) := by
    funext t
    rw [poleAt, line, add_sub_right_comm]
  rw [he]
  obtain ⟨hi, h⟩ := laplace_line_complex (lineTest f) (line_int hq hT δ) _ ha
  refine ⟨hi, ?_⟩
  have hp (x : ℝ) : lineIntegral (fun t => lineTest f t * wave x t) = pairInput f x :=
    pair_invert hq hT J δ x
  have hi' (w : XiZeros) : Integrable (diskPiece f w) := transform_int hq hT J _ w
  simp_rw [hp, disk_piece_eq] at h
  rw [h, integral_add (hi' z).integrableOn (hi' (flip z)).comp_neg.integrableOn,
    integral_comp_neg_Ioi, neg_zero]

private theorem sum_flip_order (R : ℝ) (g : XiZeros → ℂ) :
    (∑ z ∈ roots R, (XiOrder z : ℂ) * g (flip z)) =
      ∑ z ∈ roots R, (XiOrder z : ℂ) * g z := by
  refine Finset.sum_bij (fun z _ => flip z) (fun z hz => (flip_mem z R).mpr hz) ?_ ?_ ?_
  · intro z _ w _ h
    simpa only [flip_flip] using congrArg flip h
  · exact fun w hw => ⟨flip w, (flip_mem w R).mpr hw, flip_flip w⟩
  · intro z _
    rw [flip_order]

theorem disk_sum (hq : q.Prime) (hT : 0 < T) (δ R : ℝ) :
    let f := test q J T (T+δ)
    Integrable (fun t => lineTest f t * principal R (line t)) ∧
    lineIntegral (fun t => lineTest f t * principal R (line t)) =
      ∑ z ∈ roots R, spectralTerm f z := by
  intro f
  have hi (z : XiZeros) : Integrable (fun t => (XiOrder z : ℂ) * poleAt f z t) :=
    (disk_pole hq hT J δ z).1.const_mul _
  have he (t : ℝ) : lineTest f t * principal R (line t) =
      ∑ z ∈ roots R, (XiOrder z : ℂ) * poleAt f z t := by
    rw [principal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun z _ => hi z), ?_⟩
  calc
    _ = ∑ z ∈ roots R, (XiOrder z : ℂ) * lineIntegral (poleAt f z) := by
      rw [lineIntegral, integral_finsetSum _ (fun z _ => hi z), Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_const_mul, lineIntegral, mul_div_assoc]
    _ = ∑ z ∈ roots R, spectralTerm f z := by
      have hp (z : XiZeros) : lineIntegral (poleAt f z) =
          (∫ x in Set.Ioi (0:ℝ), diskPiece f z x) +
          ∫ x in Set.Iic (0:ℝ), diskPiece f (flip z) x := (disk_pole hq hT J δ z).2
      simp_rw [hp, mul_add]
      rw [Finset.sum_add_distrib,
        sum_flip_order R (fun z => ∫ x in Set.Iic (0:ℝ), diskPiece f z x),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : Integrable (diskPiece f z) := transform_int hq hT J _ z
      rw [← mul_add, add_comm, intervalIntegral.integral_Iic_add_Ioi
        hz.integrableOn hz.integrableOn]
      rfl

#check disk_sum
#print axioms disk_sum
end HilbertPolya.Spectral.PrimeBands
