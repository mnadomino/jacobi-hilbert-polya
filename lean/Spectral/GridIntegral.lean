import Spectral.GridData

/-! Detection §6.1. Whole-line error of a single translated midpoint grid. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set
open scoped Classical

variable {q J l : ℕ} {F : ℝ → ℝ} {L : ℝ}

private def gridPairs (q J l : ℕ) :=
  (Finset.univ : Finset (Fin (cellCount q J l))) ×ˢ shifts l

private def pieces (q J l : ℕ) (G : ℝ → ℝ) (x : ℝ) :=
  ∑ a ∈ gridPairs q J l,
    (trimmed q J l a.1 a.2).indicator (fun _ => G (mid q J l a.1 a.2)) x

private theorem coeff_pieces : coeff q J l F = pieces q J l F := by
  funext x
  rw [coeff, ← Finset.sum_product']
  simp only [pieces, gridPairs, Set.indicator_apply]

private theorem pieces_integrable (G : ℝ → ℝ) : Integrable (pieces q J l G) := by
  unfold pieces
  refine integrable_finsetSum _ fun a _ => ?_
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)

private theorem grid_bound (hq : q.Prime) (hF : Profile q J l F L) (x : ℝ) :
    |pieces q J l F x - F x| ≤
      (bandDomain q J l).indicator (fun _ => 1 + L * mesh q J l) x -
        pieces q J l (fun _ => 1) x := by
  have hm : 0 ≤ mesh q J l :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)) (Nat.cast_nonneg _)
  by_cases hx : ∃ a ∈ gridPairs q J l, x ∈ trimmed q J l a.1 a.2
  · obtain ⟨a, ha, hxa⟩ := hx
    have hd : x ∈ bandDomain q J l :=
      trimmed_subset_band hq (Finset.mem_Ico.mp (Finset.mem_product.mp ha).2) hxa
    have hit (G : ℝ → ℝ) : pieces q J l G x = G (mid q J l a.1 a.2) := by
      rw [pieces, Finset.sum_eq_single_of_mem a ha, Set.indicator_of_mem hxa]
      intro b _ hne
      exact Set.indicator_of_notMem (fun hb => Set.disjoint_left.mp
        (trimmed_disjoint (i := b.1) (j := b.2) (k := a.1) (r := a.2) hq hne) hb hxa) _
    rw [hit, hit, Set.indicator_of_mem hd, add_sub_cancel_left]
    refine (hF.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hF.pos)
    obtain ⟨h₁,h₂⟩ := trimmed_inner hq hxa
    unfold mid mesh
    unfold mesh at hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have miss (G : ℝ → ℝ) : pieces q J l G x = 0 :=
      Finset.sum_eq_zero fun a ha => Set.indicator_of_notMem (fun h => hx ⟨a,ha,h⟩) _
    rw [miss, miss, sub_zero, zero_sub, abs_neg, abs_of_nonneg (hF.range x).1]
    by_cases hd : x ∈ bandDomain q J l
    · rw [Set.indicator_of_mem hd]
      exact (hF.range x).2.trans (le_add_of_nonneg_right (mul_nonneg hF.pos hm))
    · rw [Set.indicator_of_notMem hd, hF.support x hd]

/-- A reversed interval is empty and still has at least the signed length. -/
private theorem covered_length :
    (cellCount q J l : ℝ) * (2*l) * (mesh q J l - 2 * trim q J l) ≤
      ∫ x, pieces q J l (fun _ => 1) x := by
  have hc : (shifts l).card = 2*l := by
    rw [shifts, Int.card_Ico]
    omega
  have hi (a : Fin (cellCount q J l) × ℤ) :
      Integrable ((trimmed q J l a.1 a.2).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  unfold pieces
  rw [integral_finsetSum _ (fun a _ => hi a)]
  calc
    _ = ∑ _a ∈ gridPairs q J l, (mesh q J l - 2 * trim q J l) := by
      simp [gridPairs, hc, nsmul_eq_mul, mul_sub]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a _ => ?_
      dsimp only [trimmed]
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one,
        Real.volume_real_Icc]
      refine le_trans ?_ (le_max_left _ _)
      unfold mesh trim
      exact le_of_eq (by ring)

theorem grid_integral {q J l : ℕ} {F : ℝ → ℝ} {L : ℝ} (hq : q.Prime)
    (hF : Profile q J l F L) :
    Integrable (fun x => coeff q J l F x - F x) ∧
      (∫ x, |coeff q J l F x - F x|) ≤ loss q J l L := by
  rw [coeff_pieces]
  have hi : Integrable F := by
    have he : (bandDomain q J l).indicator F = F := by
      funext x
      by_cases hx : x ∈ bandDomain q J l
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, hF.support x hx]
    have hf : Integrable ((bandDomain q J l).indicator F) :=
      (integrable_indicator_iff measurableSet_Icc).mpr hF.continuous.integrableOn_Icc
    rwa [he] at hf
  have hd : Integrable ((bandDomain q J l).indicator (fun _ => 1 + L * mesh q J l)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hdiff := (pieces_integrable (q := q) (J := J) (l := l) F).sub hi
  have ht := pieces_integrable (q := q) (J := J) (l := l) (fun _ => 1)
  refine ⟨hdiff, (integral_mono hdiff.abs (hd.sub ht) (grid_bound hq hF)).trans ?_⟩
  have hs : MeasurableSet (bandDomain q J l) := measurableSet_Icc
  simp only [Pi.sub_apply]
  rw [integral_sub hd ht, integral_indicator_const _ hs, smul_eq_mul]
  refine (sub_le_sub le_rfl covered_length).trans ?_
  have hn : 0 < (cellCount q J l : ℝ) := by
    have hp := hq.pos
    unfold cellCount
    positivity
  have hv : volume.real (bandDomain q J l) =
      (cellCount q J l : ℝ) * (2*l) * mesh q J l := by
    have hp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
    rw [bandDomain_eq hq, Real.volume_real_Icc_of_le (neg_le_self (by positivity)), mesh]
    field_simp
    ring
  unfold loss
  rw [hv]
  exact le_of_eq (by ring)

#check grid_integral
#print axioms grid_integral
end HilbertPolya.Spectral.PrimeBands
