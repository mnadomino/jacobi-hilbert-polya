import Spectral.ClosedPieces

/-! Chapter 30 §2. Retained log intervals and the first measurement centers.
The indices remain the original left endpoints, including for touching pieces. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.PrimeBands
open MeasureTheory Set
open scoped Classical

def retainedDelta (H : ℝ) : ℝ := 1 / (64 * (H + 1))

def retainedR (H : ℝ) : ℕ := ⌈1024 / retainedDelta H⌉₊ + 2

/-- A uniform subdivision with both endpoints. The gap budget is positive. -/
structure UniformNet (l u g : ℝ) (s : Finset ℝ) : Prop where
  grid : ∃ d : ℝ, 0 < d ∧ d ≤ g ∧
    l + (⌈(u-l)/g⌉₊ : ℝ) * d = u ∧
    s = (Finset.range (⌈(u-l)/g⌉₊ + 1)).image (fun k : ℕ => l + (k : ℝ) * d)
  endpoints : l ∈ s ∧ u ∈ s
  inside : ∀ z ∈ s, z ∈ Icc l u
  cover : ∀ v ∈ Icc l u, ∃ z ∈ s, |v - z| ≤ g

private def mesh (l u g : ℝ) : Finset ℝ :=
  let n := ⌈(u-l)/g⌉₊
  (Finset.range (n+1)).image fun k : ℕ => l + (k : ℝ) * ((u-l)/n)

private theorem mesh_spec {l u g : ℝ} (h : l < u) (hg : 0 < g) :
    UniformNet l u g (mesh l u g) := by
  let n := ⌈(u-l)/g⌉₊
  let d := (u-l) / n
  have hw := sub_pos.mpr h
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le (div_pos hw hg) (Nat.le_ceil _)
  have hd : 0 < d := div_pos hw hn
  have gap : d ≤ g := (div_le_iff₀ hn).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hg).mp (Nat.le_ceil _))
  have last : (n : ℝ) * d = u-l := mul_div_cancel₀ _ hn.ne'
  have endpt : l + (n : ℝ) * d = u := by rw [last]; ring
  have mem (k : ℕ) (hk : k ≤ n) : l + (k : ℝ) * d ∈ mesh l u g :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  refine ⟨⟨d, hd, gap, endpt, rfl⟩, ⟨by simpa using mem 0 (Nat.zero_le n),
    endpt ▸ mem n le_rfl⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    change l + (k : ℝ) * d ∈ Icc l u
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact ⟨le_add_of_nonneg_right (by positivity),
      (add_le_add_right (mul_le_mul_of_nonneg_right hkn hd.le) l).trans_eq endpt⟩
  · intro v hv
    let k := ⌊(v-l)/d⌋₊
    have hk : k ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hd).mpr (by
      rw [last]; exact sub_le_sub hv.2 le_rfl))
    have low : (k : ℝ) * d ≤ v-l :=
      (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hv.1) hd.le))
    have high : v-l < ((k : ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    exact ⟨_,mem k hk,abs_le.mpr ⟨by linarith,by linarith⟩⟩

variable {E : Set ℝ} {p : Pieces E} {H : ℝ}

/-- Data for the first measurements and the frozen band, all in log coordinates.
`rad` is the window radius a′, the amount removed at each end. -/
structure Retained (p : Pieces E) (H : ℝ) where
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  rad : ℝ → ℝ
  net : ℝ → Finset ℝ
  rad_eq : ∀ x ∈ p.left, rad x = retainedDelta H * ((p.right x - x) / 2)
  lo_eq : ∀ x ∈ p.left, lo x = x + rad x
  hi_eq : ∀ x ∈ p.left, hi x = p.right x - rad x
  rad_pos : ∀ x ∈ p.left, 0 < rad x
  rad_le : ∀ x ∈ p.left, rad x ≤ 1/4
  lt : ∀ x ∈ p.left, lo x < hi x
  uniform : ∀ x ∈ p.left, UniformNet (lo x) (hi x) (rad x / 512) (net x)
  card : ∀ x ∈ p.left, (net x).card ≤ retainedR H
  sum_length : H + 7/64 ≤ ∑ x ∈ p.left, (hi x - lo x)

namespace Retained
variable (r : Retained p H)

def band : Set ℝ := ⋃ x ∈ p.left, Icc (r.lo x) (r.hi x)

theorem concentric (x : ℝ) (hx : x ∈ p.left) :
    (r.lo x + r.hi x) / 2 = (x + p.right x) / 2 ∧
    (r.hi x - r.lo x) / 2 = (1 - retainedDelta H) * ((p.right x - x) / 2) := by
  rw [r.lo_eq x hx, r.hi_eq x hx, r.rad_eq x hx]
  constructor <;> ring

theorem cover (x : ℝ) (hx : x ∈ p.left) (v : ℝ) (hv : v ∈ Icc (r.lo x) (r.hi x)) :
    ∃ z ∈ r.net x, |v - z| ≤ r.rad x / 512 :=
  (r.uniform x hx).cover v hv

theorem window (x : ℝ) (hx : x ∈ p.left) (z : ℝ) (hz : z ∈ r.net x) :
    Icc (z - r.rad x) (z + r.rad x) ⊆ Icc x (p.right x) := by
  obtain ⟨hl, hu⟩ := (r.uniform x hx).inside z hz
  apply Icc_subset_Icc <;> linarith [r.lo_eq x hx, r.hi_eq x hx]

theorem inside (x : ℝ) (hx : x ∈ p.left) :
    Icc (r.lo x) (r.hi x) ⊆ Ioo x (p.right x) := by
  rintro v ⟨hl,hu⟩
  constructor <;> linarith [r.lo_eq x hx, r.hi_eq x hx, r.rad_pos x hx]

theorem separate : (p.left : Set ℝ).PairwiseDisjoint fun x => Icc (r.lo x) (r.hi x) := by
  intro x hx y hy hxy
  exact (p.separate hx hy hxy).mono (r.inside x hx) (r.inside y hy)

theorem length_eq : volume.real r.band = ∑ x ∈ p.left, (r.hi x - r.lo x) := by
  rw [band, measureReal_biUnion_finset r.separate (fun _ _ => measurableSet_Icc)
    (fun _ _ => measure_Icc_lt_top.ne)]
  exact Finset.sum_congr rfl fun x hx => by
    rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (r.lt x hx).le)]

theorem length : H + 7/64 ≤ volume.real r.band :=
  r.sum_length.trans_eq r.length_eq.symm

theorem volume_eq : volume.real r.band = (1 - retainedDelta H) * volume.real E := by
  rw [r.length_eq, p.length, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [r.lo_eq x hx, r.hi_eq x hx, r.rad_eq x hx]
  ring

theorem band_subset : r.band ⊆ E := by
  intro v hv
  obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp hv
  exact p.inside x hx (Ioo_subset_Icc_self (r.inside x hx hv))

theorem band_cover (v : ℝ) (hv : v ∈ r.band) :
    ∃ x ∈ p.left, v ∈ Icc (r.lo x) (r.hi x) ∧ ∃ z ∈ r.net x, |v - z| ≤ r.rad x / 512 := by
  obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp hv
  exact ⟨x,hx,hv,r.cover x hx v hv⟩

end Retained

/-- Use the ceiling of the retained length divided by a′/512, separately
on each piece. The bound on the number of centers depends only on H. -/
def Pieces.retain_of_le (p : Pieces E) (hH : 0 ≤ H) (hE : H + 1/8 ≤ volume.real E) :
    Retained p H := by
  let δ := retainedDelta H
  let rad (x : ℝ) := δ * ((p.right x - x) / 2)
  let lo (x : ℝ) := x + rad x
  let hi (x : ℝ) := p.right x - rad x
  have hd : 0 < δ := by unfold δ retainedDelta; positivity
  have hd' : δ < 1 := by
    unfold δ retainedDelta
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have pos (x : ℝ) (hx : x ∈ p.left) : 0 < rad x :=
    mul_pos hd (half_pos (sub_pos.mpr (p.size x hx).1))
  have width (x : ℝ) : hi x - lo x = (1 - δ) * (p.right x - x) := by
    dsimp [hi,lo,rad]
    ring
  have lt (x : ℝ) (hx : x ∈ p.left) : lo x < hi x := by
    rw [← sub_pos, width]
    exact mul_pos (sub_pos.mpr hd') (sub_pos.mpr (p.size x hx).1)
  refine ⟨lo, hi, rad, (fun x => mesh (lo x) (hi x) (rad x / 512)),
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, pos, ?_, lt,
    fun x hx => mesh_spec (lt x hx) (div_pos (pos x hx) (by norm_num)), ?_, ?_⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := p.size x hx
    exact (mul_le_of_le_one_left (half_pos (sub_pos.mpr h₁)).le hd'.le).trans (by linarith)
  · intro x hx
    have hr := pos x hx
    have ratio : (hi x - lo x) / (rad x / 512) ≤ 1024 / δ := by
      apply (div_le_div_iff₀ (by positivity) hd).mpr
      calc
        _ ≤ (p.right x - x) * δ := mul_le_mul_of_nonneg_right
          (by dsimp [hi,lo]; linarith) hd.le
        _ = _ := by dsimp [rad]; ring
    apply Finset.card_image_le.trans
    rw [Finset.card_range]
    exact Nat.add_le_add (Nat.ceil_le_ceil ratio) (by decide : 1 ≤ 2)
  · simp_rw [width, ← Finset.mul_sum, ← p.length]
    have budget : δ * (H + 1) = 1/64 := by
      have ha : 0 < H + 1 := by linarith
      unfold δ retainedDelta
      field_simp
    apply le_trans _ (mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hd'.le))
    linarith

/-- Entry point for the strict exceptional-length hypothesis. -/
def Pieces.retain (p : Pieces E) (hH : 0 ≤ H) (hE : H + 1/8 < volume.real E) :
    Retained p H :=
  p.retain_of_le hH hE.le

#check Pieces.retain
#print axioms mesh_spec
#print axioms Pieces.retain_of_le
#print axioms Pieces.retain
#print axioms Retained.concentric
#print axioms Retained.cover
#print axioms Retained.window
#print axioms Retained.separate
#print axioms Retained.length
#print axioms Retained.volume_eq
#print axioms Retained.band_subset
#print axioms Retained.band_cover
end HilbertPolya.Spectral.PrimeBands
