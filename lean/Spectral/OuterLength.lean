import Spectral.OuterMargin

/-! Detection §6.2. Exact logarithmic lengths of the closed unions.
The shared endpoints cost zero Lebesgue measure. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set

variable {q J l : ℕ}

theorem inner_width_pos (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l) :
    0 < mesh q J l - 2 * trim q J l := by
  have h₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hm : 2 < bandM q J l := by linarith [(outer_scale hq hJ hl).1]
  have hm₃ : 2 < bandM q J l ^ 3 :=
    hm.trans_le (le_self_pow₀ (by linarith) (by decide))
  have hp := hq.pos
  have hn : 0 < (cellCount q J l : ℝ) := by unfold cellCount; positivity
  have hlog : (2 : ℝ)⁻¹ ≤ Real.log q := by
    apply le_trans _ (Real.log_le_log (by norm_num) h₂)
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have ht := (outer_trim_le hq hJ hl).trans_lt
    ((inv_lt_inv₀ (by linarith) (by norm_num)).mpr hm₃)
  apply sub_pos.mpr
  rw [mesh, lt_div_iff₀ hn]
  exact lt_of_eq_of_lt (by ring) (ht.trans_le hlog)

theorem outer_log (b : Selection q J) (l : ℕ) :
    Real.log '' outerBand b l = ⋃ i, Icc (outerLeft b l i) (outerRight b l i) := by
  rw [outerBand, image_iUnion]
  simp only [outerCell, ← Real.image_exp_Icc, image_image, Real.log_exp, image_id']

theorem inner_log (b : Selection q J) (l : ℕ) :
    Real.log '' innerBand b l = ⋃ i, cell b l i := by
  rw [innerBand, image_iUnion]
  simp only [image_image, Real.log_exp, image_id']

theorem outer_length (b : Selection q J) (l : ℕ) (hq : q.Prime) :
    volume.real (Real.log '' outerBand b l) = Real.log q := by
  let f (i : Fin (cellCount q J l)) := Ioo (outerLeft b l i) (outerRight b l i)
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro i k hne
    refine Set.disjoint_left.mpr fun x hi hk => ?_
    rcases outer_separated b hq hne with h | h
    · exact (hi.2.trans_le h).not_ge hk.1.le
    · exact (hk.2.trans_le h).not_ge hi.1.le
  have he : (⋃ i, f i) =ᵐ[volume] Real.log '' outerBand b l := by
    rw [outer_log]
    have ha : ∀ᵐ x ∂volume, ∀ i, (x ∈ f i) = (x ∈ Icc (outerLeft b l i) (outerRight b l i)) :=
      ae_all_iff.mpr fun _ => Ioo_ae_eq_Icc
    filter_upwards [ha] with x hx
    apply propext
    simp only [mem_iUnion, hx]
  rw [← measureReal_congr he, measureReal_iUnion_fintype hd (fun _ => measurableSet_Ioo)
    (fun _ => measure_Ioo_lt_top.ne)]
  have hm := (outer_mesh_pos (J := J) (l := l) hq).le
  simp only [f, Real.volume_real_Ioo, outer_width, max_eq_left hm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mesh_total hq]

theorem inner_length (b : Selection q J) (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l) :
    volume.real (Real.log '' innerBand b l) =
      Real.log q - 2 * (cellCount q J l : ℝ) * trim q J l := by
  have hd : Pairwise (Function.onFun Disjoint (cell b l)) := by
    intro i k hne
    change Disjoint (cell b l i) (cell b l k)
    rw [cell_eq_trimmed, cell_eq_trimmed]
    exact trimmed_disjoint hq fun he => hne (congrArg Prod.fst he)
  have hw (i : Fin (cellCount q J l)) :
      volume.real (cell b l i) = mesh q J l - 2 * trim q J l := by
    rw [cell_endpoints, Real.volume_real_Icc, show
      outerRight b l i - trim q J l - (outerLeft b l i + trim q J l) =
      mesh q J l - 2 * trim q J l by linarith [outer_width b l i],
      max_eq_left (inner_width_pos hq hJ hl).le]
  rw [inner_log, measureReal_iUnion_fintype hd (fun _ => measurableSet_Icc)
    (fun _ => measure_Icc_lt_top.ne)]
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, mesh_total hq]
  ring

theorem outer_trim_loss (b : Selection q J) (hq : q.Prime) (hJ : 2 ≤ J) (hl : 0 < l) :
    volume.real ((Real.log '' outerBand b l) \ (Real.log '' innerBand b l)) =
      2 * (cellCount q J l : ℝ) * trim q J l := by
  have hs : innerBand b l ⊆ outerBand b l := fun x hx =>
    interior_subset (inner_margin b hq hJ hl hx (Metric.mem_closedBall_self (by positivity)))
  have hf : volume (Real.log '' outerBand b l) ≠ ⊤ := by
    rw [outer_log]
    exact (isCompact_iUnion (fun _ => isCompact_Icc)).measure_lt_top.ne
  have hm : MeasurableSet (Real.log '' innerBand b l) := by
    rw [inner_log]
    exact MeasurableSet.iUnion fun _ => measurableSet_Icc
  rw [measureReal_sdiff (image_mono hs) hm hf, outer_length b l hq, inner_length b hq hJ hl]
  ring

#check outer_length
#check inner_length
#check outer_trim_loss
#print axioms inner_width_pos
#print axioms outer_log
#print axioms inner_log
#print axioms outer_length
#print axioms inner_length
#print axioms outer_trim_loss
end HilbertPolya.Spectral.PrimeBands
