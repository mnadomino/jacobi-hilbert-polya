import Spectral.PrimeCells

/-! A global mesh and the actual breakpoints give the sharp finite count.
Endpoints alone may qualify. They are never given artificial length. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

structure Pieces (E : Set ℝ) where
  left : Finset ℝ
  right : ℝ → ℝ
  size : ∀ x ∈ left, x < right x ∧ right x - x ≤ 1/2
  inside : ∀ x ∈ left, Icc x (right x) ⊆ E
  separate : (left : Set ℝ).PairwiseDisjoint fun x => Ioo x (right x)
  rest : (E \ ⋃ x ∈ left, Ioo x (right x)).Finite

theorem Pieces.length {E : Set ℝ} (p : Pieces E) :
    volume.real E = ∑ x ∈ p.left, (p.right x - x) := by
  have he : E =ᵐ[volume] ⋃ x ∈ p.left, Ioo x (p.right x) := by
    have h := p.rest.measure_zero volume
    apply ae_iff.mpr
    apply measure_mono_null _ h
    intro y hy
    simp only [mem_ofPred_eq, eq_iff_iff] at hy
    have back : y ∈ ⋃ x ∈ p.left, Ioo x (p.right x) → y ∈ E := by
      simp only [mem_iUnion]
      rintro ⟨x,hx,hyx⟩
      exact p.inside x hx (Ioo_subset_Icc_self hyx)
    exact ⟨by by_contra hn; exact hy ⟨fun h' => (hn h').elim,back⟩,
      fun h' => hy ⟨fun _ => h',back⟩⟩
  rw [measureReal_congr he, measureReal_biUnion_finset p.separate
    (fun _ _ => measurableSet_Ioo) (fun _ _ =>
      measure_ne_top_of_subset Ioo_subset_Icc_self measure_Icc_lt_top.ne)]
  exact Finset.sum_congr rfl fun x hx => by
    rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr (p.size x hx).1.le)]

/-- An interior witness qualifies the whole closed gap between consecutive cuts. -/
theorem closed_pieces (E : Set ℝ) (cuts : Finset ℝ) {A B : ℝ} (hab : A ≤ B)
    (bound : E ⊆ Icc A B)
    (keep : ∀ a b : ℝ, (∀ t ∈ cuts, t ∉ Ioo a b) → Icc a b ⊆ Icc A B →
      ∀ u ∈ Ioo a b, u ∈ E → Icc a b ⊆ E) :
    ∃ p : Pieces E, (p.left.card : ℝ) ≤ cuts.card + 1 + 2*(B-A) := by
  let N := ⌊2*(B-A)⌋₊
  let mesh := (Finset.range (N+1)).image fun k : ℕ => A + (k : ℝ)/2
  let C := insert B (cuts ∪ mesh)
  let nextPt (x : ℝ) := if h : x < B then
    (C.filter (x < ·)).min' ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,h⟩⟩
    else B
  have specs (x : ℝ) (hx : x < B) : x < nextPt x ∧ nextPt x ≤ B ∧
      ∀ t ∈ C, x < t → nextPt x ≤ t := by
    simp only [nextPt, dite_eq_left hx]
    exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ _)).2,
      Finset.min'_le _ B (Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,hx⟩),
      fun t ht hxt => Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht,hxt⟩)⟩
  let s := (cuts ∪ mesh).filter fun x => A ≤ x ∧ x < B ∧ ∃ u ∈ Ioo x (nextPt x), u ∈ E
  have cover (x : ℝ) (hx : x ∈ s) : Icc x (nextPt x) ⊆ E := by
    obtain ⟨_,ha,hb,u,hu,he⟩ := Finset.mem_filter.mp hx
    have sp := specs x hb
    exact keep _ _ (fun t ht h => (sp.2.2 t (by simp [C,ht]) h.1).not_gt h.2)
      (Icc_subset_Icc ha sp.2.1) u hu he
  have short (x : ℝ) (hx : x ∈ s) : x < nextPt x ∧ nextPt x - x ≤ 1/2 := by
    obtain ⟨_,ha,hb,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlt,hle,hmin⟩ := specs x hb
    refine ⟨hlt,?_⟩
    let k := ⌊2*(x-A)⌋₊ + 1
    have h₁ : 2*(x-A) < (k : ℝ) := by
      simpa [k] using Nat.lt_floor_add_one (2*(x-A))
    have h₂ : (k : ℝ) ≤ 2*(x-A)+1 := by
      simpa [k] using add_le_add_left (Nat.floor_le (show 0 ≤ 2*(x-A) by linarith)) 1
    by_cases hk : (k : ℝ) ≤ 2*(B-A)
    · have hm : A + (k : ℝ)/2 ∈ mesh :=
        Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk)),rfl⟩
      linarith [hmin _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)) (by linarith)]
    · linarith
  have sep : (s : Set ℝ).PairwiseDisjoint fun x => Ioo x (nextPt x) := by
    have step (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (lt : x < y) :
        Disjoint (Ioo x (nextPt x)) (Ioo y (nextPt y)) := by
      have h := (specs x (Finset.mem_filter.mp hx).2.2.1).2.2 y
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp hy).1) lt
      exact Set.disjoint_left.mpr fun _ a b => (a.2.trans_le h).not_ge b.1.le
    intro x hx y hy ne
    exact (lt_or_gt_of_ne ne).elim (step x y hx hy) fun h => (step y x hy hx h).symm
  have rem : (E \ ⋃ x ∈ s, Ioo x (nextPt x)).Finite := by
    apply C.finite_toSet.subset
    rintro u ⟨he,hu⟩
    by_contra h
    have hau := (bound he).1
    have hub : u < B := lt_of_le_of_ne (bound he).2 (by
      rintro rfl; exact h (Finset.mem_insert_self ..))
    have ha : A ∈ cuts ∪ mesh := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),by simp⟩)
    let T := (cuts ∪ mesh).filter (· ≤ u)
    have ha' : A ∈ T := Finset.mem_filter.mpr ⟨ha,hau⟩
    let x := T.max' ⟨A,ha'⟩
    have hx : x ∈ T := Finset.max'_mem _ _
    have hax : A ≤ x := Finset.le_max' _ _ ha'
    obtain ⟨hx',hxu⟩ := Finset.mem_filter.mp hx
    have lt := hxu.trans_lt hub
    have hu' : u ∈ Ioo x (nextPt x) := by
      refine ⟨lt_of_le_of_ne hxu (fun e => h (e ▸ Finset.mem_insert_of_mem hx')),?_⟩
      by_contra! hle
      have hm : nextPt x ∈ C := by
        simp only [nextPt, dite_eq_left lt]
        exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
      have ht : nextPt x ∈ T := Finset.mem_filter.mpr
        ⟨(Finset.mem_insert.mp hm).resolve_left (hle.trans_lt hub).ne,hle⟩
      exact (specs x lt).1.not_ge (Finset.le_max' _ _ ht)
    exact hu (mem_iUnion₂.mpr ⟨x,Finset.mem_filter.mpr ⟨hx',hax,lt,u,hu',he⟩,hu'⟩)
  refine ⟨⟨s,nextPt,short,cover,sep,rem⟩,?_⟩
  change (s.card : ℝ) ≤ _
  have c : s.card ≤ cuts.card + (N+1) := (Finset.card_filter_le ..).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans (Finset.card_range _).le) _))
  have c' : (s.card : ℝ) ≤ cuts.card + ((N : ℝ)+1) := by exact_mod_cast c
  have hn : (N : ℝ) ≤ 2*(B-A) := Nat.floor_le (by linarith)
  linarith

#print axioms Pieces.length
#print axioms closed_pieces
end HilbertPolya.Spectral.PrimeBands
