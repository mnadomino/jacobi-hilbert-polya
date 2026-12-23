import Spectral.BandQueries

/-! Supplement H. Only a single fixed closed log interval is needed.
No separation, multiplicity convention or uniformity in the endpoints. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Filter Set
open scoped Classical

open Real
open scoped Topology

def IntervalMass : Prop :=
  ∀ a b : ℝ, Tendsto (logMass (Icc a b) 0) (𝓝[>] 0) (𝓝 (max (b-a) 0))

theorem IntervalMass.shift (h : IntervalMass) (a b w : ℝ) :
    Tendsto (logMass (Icc a b) w) (𝓝[>] 0) (𝓝 (volume.real (Icc a b))) := by
  have he : logMass (Icc a b) w = logMass (Icc (a-w) (b-w)) 0 := by
    funext x
    apply tsum_congr
    intro p
    simp only [mem_Icc,add_zero,sub_le_iff_le_add,le_sub_iff_add_le]
  rw [he,Real.volume_real_Icc,← show b-w-(a-w) = b-a by ring]
  exact h _ _

theorem mass_finite {I : Set ℝ} {B : ℝ} (hi : ∀ y ∈ I, y ≤ B)
    (w x : ℝ) {N : ℕ} (hn : exp (B - log x - w) < N) :
    logMass I w x = ∑ p ∈ Finset.range N,
      if p.Prime ∧ log p + log x + w ∈ I then weight p else 0 := by
  apply tsum_eq_sum
  intro p hp
  apply ite_eq_right
  rintro ⟨hpr,hm⟩
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  have he : (p : ℝ) ≤ exp (B - log x - w) := (log_le_iff_le_exp hp').mp
    (by linarith [hi _ hm])
  exact hp (Finset.mem_range.mpr (by exact_mod_cast he.trans_lt hn))

theorem mass_union {I J : Set ℝ} (hi : IsCompact I) (hj : IsCompact J) (w x : ℝ) :
    logMass (I ∪ J) w x =
      logMass I w x + logMass J w x - logMass (I ∩ J) w x := by
  obtain ⟨B,hb⟩ := (hi.union hj).bddAbove
  obtain ⟨N,hn⟩ := exists_nat_gt (exp (B - log x - w))
  have h (K : Set ℝ) (hk : K ⊆ I ∪ J) :=
    mass_finite (I := K) (fun y hy => hb (hk hy)) w x hn
  rw [h _ (Subset.refl _), h _ subset_union_left, h _ subset_union_right,
    h _ (inter_subset_left.trans subset_union_left), ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> by_cases h₁ : log p + log x + w ∈ I <;>
    by_cases h₂ : log p + log x + w ∈ J <;> simp [hp,h₁,h₂]

theorem IntervalMass.unions (h : IntervalMass) : FixedBands := by
  intro s lo hi w
  induction s using Finset.induction_on generalizing lo hi with
  | empty =>
    have he : logMass ∅ w = fun _ => 0 := by funext x; simp [logMass]
    simp [he]
  | @insert a s _ ih =>
    let I := Icc (lo a) (hi a)
    let J := ⋃ i ∈ s, Icc (lo i) (hi i)
    have hI : IsCompact I := isCompact_Icc
    have hJ : IsCompact J := s.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)
    have hcap : Tendsto (logMass (I ∩ J) w) (𝓝[>] 0) (𝓝 (volume.real (I ∩ J))) := by
      simp only [I,J,inter_iUnion,Icc_inter_Icc]
      exact ih _ _
    have he : (⋃ i ∈ insert a s, Icc (lo i) (hi i)) = I ∪ J := by
      simp [I,J]
    rw [he]
    have hm : volume.real (I ∪ J) = volume.real I + volume.real J - volume.real (I ∩ J) :=
      eq_sub_of_add_eq (measureReal_union_add_inter hJ.measurableSet
        hI.measure_lt_top.ne hJ.measure_lt_top.ne)
    rw [hm, show logMass (I ∪ J) w = fun x =>
      logMass I w x + logMass J w x - logMass (I ∩ J) w x from funext (mass_union hI hJ w)]
    exact ((h.shift _ _ _).add (ih lo hi)).sub hcap

#check IntervalMass.unions
#print axioms IntervalMass.shift
#print axioms mass_finite
#print axioms mass_union
#print axioms IntervalMass.unions
end HilbertPolya.Spectral.PrimeBands
