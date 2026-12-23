import Spectral.BoxData
import Spectral.GaussianSeries

/-! Exact ranges for the odd powers and positive denominators in a
single integrated Taylor coefficient. Each extreme is a genuine corner. -/
set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Normal
open GreedyCost GreedyCost.Box Filter Topology

def oddBox (a : Box) (k : ℕ) : Box := ⟨a.lo^(2*k+1),a.hi^(2*k+1)⟩
def den (V : ℚ) (k : ℕ) : ℚ := (2*(k : ℚ)+1)*k.factorial*V^k
def denBox (V : Box) (k : ℕ) : Box := ⟨den V.lo k,den V.hi k⟩
def termBox (A B V : Box) (k : ℕ) :=
  ((pt ((-1 : ℚ)^k)).times ((oddBox B k).minus (oddBox A k))).divide (denBox V k)

variable {A B V : Box} {a b v : ℝ}

theorem odd_holds (ha : A.Holds a) (k : ℕ) : (oddBox A k).Holds (a^(2*k+1)) := by
  have h : Odd (2*k+1) := ⟨k,by omega⟩
  simp only [Holds,oddBox,Rat.cast_pow,h.pow_le_pow]
  exact ha

theorem den_holds (hv : V.Holds (2*v)) (hp : 0 < V.lo) (k : ℕ) :
    (denBox V k).Holds ((2*(k : ℝ)+1)*k.factorial*(2*v)^k) := by
  have h : 0 < (V.lo : ℝ) := by exact_mod_cast hp
  simp only [Holds,denBox,den]
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hv.1 k) (by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.le.trans hv.1) hv.2 k) (by positivity)⟩

theorem odd_tends {A : ℕ → Box} (ha : Tends A a) (k : ℕ) :
    Tends (fun d => oddBox (A d) k) (a^(2*k+1)) := by
  simp only [Tends,oddBox,Rat.cast_pow]
  exact ⟨ha.1.pow _,ha.2.pow _⟩

theorem den_tends {V : ℕ → Box} (hv : Tends V (2*v)) (k : ℕ) :
    Tends (fun d => denBox (V d) k) ((2*(k : ℝ)+1)*k.factorial*(2*v)^k) := by
  simp only [Tends,denBox,den]
  push_cast
  exact ⟨(hv.1.pow _).const_mul _,(hv.2.pow _).const_mul _⟩

private def edge (A : Box) (x : ℚ) := x = A.lo ∨ x = A.hi

private theorem corner {x : ℚ} (hx : edge (A.times B) x) :
    ∃ y z, edge A y ∧ edge B z ∧ x = y*z := by
  rcases hx with rfl|rfl
  · simp only [times]
    rcases min_choice (min (A.lo*B.lo) (A.lo*B.hi)) (min (A.hi*B.lo) (A.hi*B.hi)) with e|e <;> rw [e]
    · rcases min_choice (A.lo*B.lo) (A.lo*B.hi) with e|e
      · exact ⟨_,_,Or.inl rfl,Or.inl rfl,e⟩
      · exact ⟨_,_,Or.inl rfl,Or.inr rfl,e⟩
    · rcases min_choice (A.hi*B.lo) (A.hi*B.hi) with e|e
      · exact ⟨_,_,Or.inr rfl,Or.inl rfl,e⟩
      · exact ⟨_,_,Or.inr rfl,Or.inr rfl,e⟩
  · simp only [times]
    rcases max_choice (max (A.lo*B.lo) (A.lo*B.hi)) (max (A.hi*B.lo) (A.hi*B.hi)) with e|e <;> rw [e]
    · rcases max_choice (A.lo*B.lo) (A.lo*B.hi) with e|e
      · exact ⟨_,_,Or.inl rfl,Or.inl rfl,e⟩
      · exact ⟨_,_,Or.inl rfl,Or.inr rfl,e⟩
    · rcases max_choice (A.hi*B.lo) (A.hi*B.hi) with e|e
      · exact ⟨_,_,Or.inr rfl,Or.inl rfl,e⟩
      · exact ⟨_,_,Or.inr rfl,Or.inr rfl,e⟩

private theorem endpoint {k : ℕ} {x : ℚ} (hx : edge (termBox A B V k) x) :
    ∃ i j w, edge A i ∧ edge B j ∧ edge V w ∧
      (x : ℝ) = gaussianTerm ((w:ℝ)/2) i j k := by
  unfold termBox divide at hx
  obtain ⟨n,z,hn,hz,rfl⟩ := corner hx
  obtain ⟨s,t,hs,ht,rfl⟩ := corner hn
  have es : s = (-1:ℚ)^k := hs.elim id id
  subst s
  have h₁ : ∃ i j, edge A i ∧ edge B j ∧ t = j^(2*k+1) - i^(2*k+1) := by
    rcases ht with ht|ht
    · exact ⟨_,_,Or.inr rfl,Or.inl rfl,ht⟩
    · exact ⟨_,_,Or.inl rfl,Or.inr rfl,ht⟩
  have h₂ : ∃ w, edge V w ∧ z = (den w k)⁻¹ := by
    rcases hz with hz|hz
    · exact ⟨_,Or.inr rfl,hz⟩
    · exact ⟨_,Or.inl rfl,hz⟩
  obtain ⟨i,j,hi,hj,rfl⟩ := h₁
  obtain ⟨w,hw,rfl⟩ := h₂
  refine ⟨i,j,w,hi,hj,hw,?_⟩
  unfold gaussianTerm den
  push_cast
  rw [show 2 * ((w:ℝ)/2) = w by ring,div_eq_mul_inv]

theorem termBox_bound {M c : ℚ} (hc : 0 < c) (hv : c ≤ V.lo) (hw : V.lo ≤ V.hi)
    (ha : -M ≤ A.lo ∧ A.lo ≤ A.hi ∧ A.hi ≤ M)
    (hb : -M ≤ B.lo ∧ B.lo ≤ B.hi ∧ B.hi ≤ M) (k : ℕ) :
    |((termBox A B V k).lo : ℝ)| ≤ 2*(M:ℝ)*((M:ℝ)^2/c)^k/k.factorial ∧
    |((termBox A B V k).hi : ℝ)| ≤ 2*(M:ℝ)*((M:ℝ)^2/c)^k/k.factorial := by
  suffices ∀ x, edge (termBox A B V k) x →
      |(x:ℝ)| ≤ 2*(M:ℝ)*((M:ℝ)^2/c)^k/k.factorial from
    ⟨this _ (Or.inl rfl),this _ (Or.inr rfl)⟩
  intro x hx
  obtain ⟨i,j,w,hi,hj,hu,he⟩ := endpoint hx
  rw [he]
  apply gaussianTerm_bound (by exact_mod_cast hc)
  · rw [show 2 * ((w:ℝ)/2) = w by ring]
    exact_mod_cast (show c ≤ w by rcases hu with rfl|rfl <;> linarith)
  · exact_mod_cast (show |i| ≤ M by rw [abs_le]; rcases hi with rfl|rfl <;> constructor <;> linarith)
  · exact_mod_cast (show |j| ≤ M by rw [abs_le]; rcases hj with rfl|rfl <;> constructor <;> linarith)

#print axioms termBox_bound
end HilbertPolya.Spectral.PrimeBands.Normal
