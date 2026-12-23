import Spectral.OperatorAdjoint

/-! Upper bounds for generalized eigenspaces by induction on shifted powers. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorRoots
open OperatorAdjoint OperatorQuotJets
open scoped BigOperators

/-- The actual generator minus the scalar, on the same operator domain. -/
def shift (a : ℂ) : Y Theta.K →ₗ.[ℂ] Y Theta.K :=
  ⟨(generator Theta.K).domain,
    (generator Theta.K).toFun - a • (generator Theta.K).domain.subtype⟩

/-- Graph of the iterated shifted map. Each step requires membership in
the original operator domain. The zeroth iterate is the identity. -/
def ShiftIterates (a : ℂ) : ℕ → Y Theta.K → Y Theta.K → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ hx : x ∈ (shift a).domain,
      ShiftIterates a n (shift a ⟨x,hx⟩) y

/-- Kernel of the n-th shifted power, with its iterated domain. -/
def rootAt (a : ℂ) : ℕ → Submodule ℂ (Y Theta.K)
  | 0 => ⊥
  | n+1 => ((rootAt a n).comap (shift a).toFun).map (shift a).domain.subtype

theorem mem_rootAt_succ (a : ℂ) (n : ℕ) (x : Y Theta.K) :
    x ∈ rootAt a (n+1) ↔ ∃ hx : x ∈ (shift a).domain,
      shift a ⟨x,hx⟩ ∈ rootAt a n := by
  rw [rootAt,Submodule.mem_map]
  constructor
  · rintro ⟨⟨x',hx'⟩,hy,e⟩
    change x' = x at e
    subst x'
    exact ⟨hx',hy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨x,hx⟩,hy,rfl⟩

theorem mem_rootAt_iff (a : ℂ) (n : ℕ) (x : Y Theta.K) :
    x ∈ rootAt a n ↔ ShiftIterates a n x 0 := by
  induction n generalizing x with
  | zero => simp [rootAt,ShiftIterates]
  | succ n ih =>
    rw [mem_rootAt_succ,ShiftIterates]
    exact exists_congr (fun hx => ih (shift a ⟨x,hx⟩))

theorem rootAt_mono (a : ℂ) : Monotone (rootAt a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    simp only [rootAt]
    exact Submodule.map_mono (Submodule.comap_mono ih)

/-- Algebraic generalized eigenspace, with no topological closure. -/
def rootSpace (a : ℂ) : Submodule ℂ (Y Theta.K) := ⨆ n, rootAt a n

theorem mem_rootSpace_iff (a : ℂ) (x : Y Theta.K) :
    x ∈ rootSpace a ↔ ∃ n, ShiftIterates a n x 0 := by
  rw [rootSpace,Submodule.mem_iSup_of_directed _ (rootAt_mono a).directed_le]
  exact exists_congr (fun n => mem_rootAt_iff a n x)

private theorem jet_shift {a s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (x : domain Theta.K) :
    actualJet hs hj (shift a x) =
      (s-a)*actualJet hs hj x.val +
        (j:ℂ)*actualJet hs ((Nat.sub_le j 1).trans_lt hj) x.val := by
  change actualJet hs hj (G Theta.K x - a • x.val) = _
  rw [map_sub,map_smul,actualJet_G]
  simp only [smul_eq_mul]
  ring

/-- Every finite shifted-power kernel is invisible to the jets at any
other node. The outer induction uses only the domain of the next step. -/
theorem jet_rootAt_off {a s : ℂ} (hs : s ∈ Arithmetic.XiZeros) (hne : s ≠ a)
    {n : ℕ} {x : Y Theta.K} (hx : x ∈ rootAt a n)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) : actualJet hs hj x = 0 := by
  induction n generalizing x j with
  | zero =>
    have he : x = 0 := (mem_rootAt_iff a 0 x).mp hx
    rw [he,map_zero]
  | succ n ih =>
    obtain ⟨hy,hshift⟩ := (mem_rootAt_succ a n x).mp hx
    have stepJet (i : ℕ) (hi : i < Arithmetic.XiOrder s) :
        (s-a)*actualJet hs hi x +
          (i:ℂ)*actualJet hs ((Nat.sub_le i 1).trans_lt hi) x = 0 := by
      rw [← jet_shift hs hi ⟨x,hy⟩]
      exact ih hshift hi
    induction j with
    | zero =>
      apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
      simpa only [Nat.cast_zero,zero_mul,add_zero] using stepJet 0 hj
    | succ j ihj =>
      have hprev := ihj (Nat.lt_of_succ_lt hj)
      apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
      simpa only [Nat.succ_sub_one,hprev,mul_zero,add_zero] using stepJet (j+1) hj

theorem jet_rootSpace_off {a s : ℂ} (hs : s ∈ Arithmetic.XiZeros) (hne : s ≠ a)
    {x : Y Theta.K} (hx : x ∈ rootSpace a) {j : ℕ} (hj : j < Arithmetic.XiOrder s) :
    actualJet hs hj x = 0 := by
  obtain ⟨n,hn⟩ := (mem_rootSpace_iff a x).mp hx
  exact jet_rootAt_off hs hne ((mem_rootAt_iff a n x).mpr hn) hj

@[simp]
theorem rootSpace_off {a : ℂ} (ha : a ∉ Arithmetic.XiZeros) : rootSpace a = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  apply actualJet_separates x 0
  intro s hs j hj
  have hne : s ≠ a := fun he => ha (he ▸ hs)
  rw [map_zero]
  exact jet_rootSpace_off hs hne hx hj

private theorem node_of_index {a : ℂ} (j : Fin (Arithmetic.XiOrder a)) :
    a ∈ Arithmetic.XiZeros :=
  (Arithmetic.XiOrder_pos_iff a).mp (Nat.zero_lt_of_lt j.isLt)

/-- Only the jets at the target node are needed on this subspace.
The target is the zero-dimensional function space off the zeros. -/
def coordinates (a : ℂ) : rootSpace a →ₗ[ℂ] (Fin (Arithmetic.XiOrder a) → ℂ) :=
  LinearMap.pi fun j =>
    (actualJet (node_of_index j) j.isLt).toLinearMap.comp (rootSpace a).subtype

theorem coordinates_injective (a : ℂ) : Function.Injective (coordinates a) := by
  intro x y hxy
  apply Subtype.ext
  apply actualJet_separates x.val y.val
  intro s hs j hj
  by_cases e : s = a
  · subst s
    exact congrFun hxy ⟨j,hj⟩
  · rw [jet_rootSpace_off hs e x.property hj,jet_rootSpace_off hs e y.property hj]

/-- Finiteness is a consequence of the jet injection, not a hypothesis
about the ambient operator or its resolvent. -/
theorem rootSpace_finite (a : ℂ) : FiniteDimensional ℂ (rootSpace a) :=
  FiniteDimensional.of_injective (coordinates a) (coordinates_injective a)

theorem rootSpace_finrank_le (a : ℂ) :
    Module.finrank ℂ (rootSpace a) ≤ Arithmetic.XiOrder a := by
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective (coordinates_injective a)

#check mem_rootAt_iff
#check mem_rootSpace_iff
#check jet_rootAt_off
#check rootSpace_off
#check coordinates_injective
#check rootSpace_finite
#check rootSpace_finrank_le
#print axioms mem_rootAt_iff
#print axioms mem_rootSpace_iff
#print axioms jet_rootAt_off
#print axioms rootSpace_off
#print axioms coordinates_injective
#print axioms rootSpace_finite
#print axioms rootSpace_finrank_le

end HilbertPolya.Spectral.Translation.OperatorRoots
