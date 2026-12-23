import Spectral.OperatorRoots

/-! Fredholm lower bounds and resolvent exclusion for the actual generator. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorLower
open OperatorAdjoint OperatorQuotJets OperatorRoots
open scoped InnerProductSpace

abbrev Space := Y Theta.K

/-- The bounded factor for G − a after the known resolvent at w. -/
def pencil (w : ℂ) (hw : 1 < w.im) (a : ℂ) : Space →L[ℂ] Space :=
  ContinuousLinearMap.id ℂ Space + (w-a) • D Theta.K w hw

/-- The algebraic part of the index-zero Fredholm hypothesis on the pencil.
Finite-dimensional kernels follow from the checked quotient jets. -/
structure IndexZero (w : ℂ) (hw : 1 < w.im) : Prop where
  finiteCoker : ∀ a, FiniteDimensional ℂ (Space ⧸ (pencil w hw a).range)
  balanced : ∀ a, Module.finrank ℂ (pencil w hw a).ker =
    Module.finrank ℂ (Space ⧸ (pencil w hw a).range)

private theorem pencil_shift_D {w : ℂ} (hw : 1 < w.im) (a : ℂ) (x : Space) :
    (shift a) ⟨D Theta.K w hw x,D_mem_domain hw x⟩ = pencil w hw a x := by
  change G Theta.K ⟨D Theta.K w hw x,D_mem_domain hw x⟩ - a • D Theta.K w hw x =
    x + (w-a) • D Theta.K w hw x
  have e := G_D (K := Theta.K) hw x
  rw [sub_eq_iff_eq_add] at e
  rw [e,sub_smul]
  abel

private theorem D_shift {w : ℂ} (hw : 1 < w.im) (a : ℂ) (x : domain Theta.K) :
    D Theta.K w hw (shift a x) = pencil w hw a x.val := by
  change D Theta.K w hw (G Theta.K x - a • x.val) =
    x.val+(w-a) • D Theta.K w hw x.val
  calc
    _ = D Theta.K w hw (G Theta.K x-w • x.val)+(w-a) • D Theta.K w hw x.val := by
      simp only [map_sub,map_smul,sub_smul]
      abel
    _ = _ := by rw [D_G hw x]

private theorem D_injective {w : ℂ} (hw : 1 < w.im) :
    Function.Injective (D Theta.K w hw) := by
  intro x y h
  let f (t : domain Theta.K) := G Theta.K t-w • t.val
  exact (G_D (K := Theta.K) hw x).symm.trans
    ((congrArg f (Subtype.ext h)).trans (G_D (K := Theta.K) hw y))

theorem pencil_ker {w : ℂ} (hw : 1 < w.im) (a : ℂ) :
    (pencil w hw a).ker = rootAt a 1 := by
  ext x
  rw [LinearMap.mem_ker,mem_rootAt_iff]
  change pencil w hw a x = 0 ↔ ∃ hx : x ∈ (shift a).domain, shift a ⟨x,hx⟩ = 0
  constructor
  · intro hx
    have e : x + (w-a) • D Theta.K w hw x = 0 := hx
    have hy : x ∈ domain Theta.K := by
      rw [eq_neg_of_add_eq_zero_left e]
      exact (domain Theta.K).neg_mem ((domain Theta.K).smul_mem _ (D_mem_domain hw x))
    refine ⟨hy,D_injective hw ?_⟩
    exact (D_shift hw a ⟨x,hy⟩).trans (hx.trans (map_zero _).symm)
  · rintro ⟨hx,h⟩
    exact (D_shift hw a ⟨x,hx⟩).symm.trans
      ((congrArg (D Theta.K w hw) h).trans (map_zero _))

theorem pencil_range {w : ℂ} (hw : 1 < w.im) (a : ℂ) :
    (pencil w hw a).range = (shift a).toFun.range := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨D Theta.K w hw y,D_mem_domain hw y⟩,pencil_shift_D hw a y⟩
  · rintro ⟨y,rfl⟩
    let t : domain Theta.K := y
    refine ⟨G Theta.K t-w • t.val,?_⟩
    change pencil w hw a (G Theta.K t-w • t.val) = shift a t
    exact (pencil_shift_D hw a _).symm.trans (congrArg (shift a) (Subtype.ext (D_G hw t)))

private theorem jet_shift_same {a : ℂ} (ha : a ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder a) (x : domain Theta.K) :
    actualJet ha hj (shift a x) =
      (j:ℂ) * actualJet ha ((Nat.sub_le j 1).trans_lt hj) x.val := by
  change actualJet ha hj (G Theta.K x-a • x.val) = _
  rw [map_sub,map_smul,actualJet_G]
  simp [smul_eq_mul]

private theorem eigen_jet_below {a : ℂ} (ha : a ∈ Arithmetic.XiZeros)
    {x : Space} (hx : x ∈ rootAt a 1) {j : ℕ} (hj : j+1 < Arithmetic.XiOrder a) :
    actualJet ha (Nat.lt_of_succ_lt hj) x = 0 := by
  obtain ⟨hdom,h⟩ := (mem_rootAt_iff a 1 x).mp hx
  change shift a ⟨x,hdom⟩ = 0 at h
  have e := jet_shift_same ha hj ⟨x,hdom⟩
  have e' := (map_zero (actualJet ha hj)).symm.trans
    ((congrArg (actualJet ha hj) h).symm.trans e)
  exact (mul_eq_zero.mp e'.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero j)

private theorem order_pos {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) :
    0 < Arithmetic.XiOrder a := (Arithmetic.XiOrder_pos_iff a).mpr ha

private theorem last_lt {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) :
    Arithmetic.XiOrder a - 1 < Arithmetic.XiOrder a := Nat.sub_lt (order_pos ha) (by decide)

private def lastJet {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) : rootAt a 1 →ₗ[ℂ] ℂ :=
  (actualJet ha (last_lt ha)).toLinearMap.comp (rootAt a 1).subtype

private theorem lastJet_inj {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) :
    Function.Injective (lastJet ha) := by
  intro x y he
  apply Subtype.ext
  apply actualJet_separates x.val y.val
  intro s hs j hj
  by_cases e : s = a
  · subst s
    by_cases top : j = Arithmetic.XiOrder a-1
    · subst j
      exact he
    · have hj' : j+1 < Arithmetic.XiOrder a := by omega
      rw [eigen_jet_below hs x.property hj',eigen_jet_below hs y.property hj']
  · rw [jet_rootAt_off hs e x.property hj,jet_rootAt_off hs e y.property hj]

private theorem eigen_finrank_le {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) :
    Module.finrank ℂ (rootAt a 1) ≤ 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective (lastJet_inj ha)

private abbrev headJet {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) : Space →ₗ[ℂ] ℂ :=
  (actualJet ha (order_pos ha)).toLinearMap

private theorem head_ne_zero {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) : headJet ha ≠ 0 := by
  intro hz
  apply k_zero_ne_zero ha (order_pos ha)
  apply (InnerProductSpace.toDual ℂ Space).injective
  apply ContinuousLinearMap.ext
  intro y
  rw [InnerProductSpace.toDual_apply_apply,InnerProductSpace.toDual_apply_apply,inner_zero_left,k_inner]
  exact congrFun (congrArg DFunLike.coe hz) y

private theorem range_le_head {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) :
    (shift a).toFun.range ≤ (headJet ha).ker := by
  rintro _ ⟨x,rfl⟩
  change actualJet ha (order_pos ha) (shift a x) = 0
  simpa using jet_shift_same ha (order_pos ha) x

/-- At a zero the shifted generator has range exactly the vanishing
hyperplane of its zeroth jet. The eigenspace is one-dimensional. -/
theorem range_and_eigen {w a : ℂ} {hw : 1 < w.im} (hF : IndexZero w hw)
    (ha : a ∈ Arithmetic.XiZeros) :
    (shift a).toFun.range = (headJet ha).ker ∧ Module.finrank ℂ (rootAt a 1) = 1 := by
  let B := pencil w hw a
  have hb : B.range ≤ (headJet ha).ker := by
    rw [pencil_range hw a]
    exact range_le_head ha
  let L := B.range.liftQ (headJet ha) hb
  have hs : Function.Surjective L := by
    have hs' := LinearMap.surjective_of_ne_zero (head_ne_zero ha)
    intro x
    obtain ⟨y,rfl⟩ := hs' x
    exact ⟨B.range.mkQ y,rfl⟩
  let _ : FiniteDimensional ℂ (Space ⧸ B.range) := hF.finiteCoker a
  have eq : Module.finrank ℂ (rootAt a 1) = Module.finrank ℂ (Space ⧸ B.range) := by
    rw [← pencil_ker hw a]
    exact hF.balanced a
  have hlo : 1 ≤ Module.finrank ℂ (Space ⧸ B.range) := by
    simpa using LinearMap.finrank_le_finrank_of_surjective hs
  have hdim : Module.finrank ℂ (Space ⧸ B.range) = 1 :=
    le_antisymm (eq ▸ eigen_finrank_le ha) hlo
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hdim)).mpr hs
  refine ⟨?_,eq.trans hdim⟩
  rw [← pencil_range hw a]
  apply le_antisymm hb
  intro x hx
  have hx' : L (B.range.mkQ x) = L 0 := by
    rw [map_zero]
    change headJet ha x = 0
    exact hx
  exact (Submodule.Quotient.mk_eq_zero _).mp (hi hx')

private abbrev J {a : ℂ} (ha : a ∈ Arithmetic.XiZeros)
    (i : Fin (Arithmetic.XiOrder a)) (x : Space) : ℂ := actualJet ha i.isLt x

private theorem lift_coordinates {w a : ℂ} {hw : 1 < w.im} (hF : IndexZero w hw)
    (ha : a ∈ Arithmetic.XiZeros) (n : ℕ) :
    ∀ u : Fin (Arithmetic.XiOrder a) → ℂ,
      (∀ i, i.val+n < Arithmetic.XiOrder a → u i = 0) →
      ∃ x ∈ rootAt a n, ∀ i, J ha i x = u i := by
  let last : Fin (Arithmetic.XiOrder a) := ⟨_,last_lt ha⟩
  obtain ⟨hr,hd⟩ := range_and_eigen hF ha
  let _ : FiniteDimensional ℂ (rootAt a 1) := FiniteDimensional.of_injective _ (lastJet_inj ha)
  have hlast : Function.Surjective (lastJet ha) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hd)).mp (lastJet_inj ha)
  obtain ⟨b,hb⟩ := hlast 1
  induction n with
  | zero =>
    intro u hu
    refine ⟨0,Submodule.zero_mem _,fun i => ?_⟩
    change actualJet ha i.isLt 0 = u i
    rw [map_zero,hu i (by simp)]
  | succ n ih =>
    intro u hu
    let pred (i : Fin (Arithmetic.XiOrder a)) : Fin (Arithmetic.XiOrder a) :=
      ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩
    let v (i : Fin (Arithmetic.XiOrder a)) := (i.val:ℂ)*u (pred i)
    obtain ⟨z,hz,hzj⟩ := ih v (fun i hi => by
      by_cases e : i.val = 0
      · simp [v,e]
      · have hh : (pred i).val+(n+1) < Arithmetic.XiOrder a := by
          change i.val-1+(n+1) < Arithmetic.XiOrder a
          omega
        simp [v,hu (pred i) hh])
    have hzR : z ∈ (shift a).toFun.range := by
      rw [hr]
      change J ha ⟨0,order_pos ha⟩ z = 0
      rw [hzj]
      simp [v]
    obtain ⟨y,hy⟩ := hzR
    have hyRoot : y.val ∈ rootAt a (n+1) := by
      refine (mem_rootAt_succ _ _ _).mpr ⟨y.property,?_⟩
      change (shift a).toFun y ∈ rootAt a n
      rwa [hy]
    let x := y.val + (u last-J ha last y.val) • b.val
    refine ⟨x, (rootAt a (n+1)).add_mem hyRoot
      ((rootAt a (n+1)).smul_mem _ ((rootAt_mono a) (by omega : 1 ≤ n+1) b.property)),fun i => ?_⟩
    by_cases e : i = last
    · subst i
      have hb' : J ha last b.val = 1 := hb
      simp [x,hb',smul_eq_mul]
    · have hi : i.val+1 < Arithmetic.XiOrder a := by
        have hne : i.val ≠ Arithmetic.XiOrder a-1 := fun h => e (Fin.ext h)
        have hit := i.isLt
        omega
      let next : Fin (Arithmetic.XiOrder a) := ⟨i.val+1,hi⟩
      have same := jet_shift_same ha hi y
      change J ha next ((shift a).toFun y) = (↑(i.val+1:ℕ):ℂ)*J ha i y.val at same
      rw [hy,hzj] at same
      have hp : pred next = i := Fin.ext (Nat.add_sub_cancel i.val 1)
      have hval : J ha i y.val = u i := by
        apply mul_left_cancel₀ (show (↑(i.val+1:ℕ):ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero i.val)
        exact (show (↑(i.val+1:ℕ):ℂ)*u (pred next) = _ from same).symm.trans
          (congrArg ((↑(i.val+1:ℕ):ℂ) * ·) (congrArg u hp))
      change actualJet ha i.isLt (y.val + (u last-J ha last y.val) • b.val) = u i
      rw [map_add,map_smul,show actualJet ha i.isLt y.val = u i from hval,
        eigen_jet_below ha b.property hi,smul_zero,add_zero]

theorem coordinates_surjective {w a : ℂ} {hw : 1 < w.im} (hF : IndexZero w hw)
    (ha : a ∈ Arithmetic.XiZeros) : Function.Surjective (coordinates a) := by
  intro u
  obtain ⟨x,hx,hj⟩ := lift_coordinates hF ha (Arithmetic.XiOrder a) u (fun i hi => by omega)
  exact ⟨⟨x,Submodule.mem_iSup_of_mem (Arithmetic.XiOrder a) hx⟩,funext hj⟩

theorem rootSpace_finrank {w a : ℂ} {hw : 1 < w.im} (hF : IndexZero w hw)
    (ha : a ∈ Arithmetic.XiZeros) :
    Module.finrank ℂ (rootSpace a) = Arithmetic.XiOrder a := by
  have e := LinearEquiv.ofBijective (coordinates a)
    ⟨coordinates_injective a,coordinates_surjective hF ha⟩
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using e.finrank_eq

private theorem roots_domain (a : ℂ) : rootSpace a ≤ (shift a).domain := by
  intro x hx
  obtain ⟨n,hn⟩ := (mem_rootSpace_iff a x).mp hx
  cases n with
  | zero =>
    change x = 0 at hn
    rw [hn]
    exact Submodule.zero_mem _
  | succ n => exact hn.choose

private theorem roots_shift_mem (a : ℂ) (x : rootSpace a) :
    shift a ⟨x.val,roots_domain a x.property⟩ ∈ rootSpace a := by
  obtain ⟨n,hn⟩ := (mem_rootSpace_iff a x.val).mp x.property
  cases n with
  | zero =>
    change x.val = 0 at hn
    have he : (⟨x.val,roots_domain a x.property⟩ : (shift a).domain) = 0 := Subtype.ext hn
    rw [he,LinearPMap.map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨hx,hn⟩ := hn
    exact (mem_rootSpace_iff a _).mpr ⟨n,hn⟩

/-- The shifted generator preserves its algebraic root space. -/
def rootShift (a : ℂ) : rootSpace a →ₗ[ℂ] rootSpace a :=
  ((shift a).toFun.comp (Submodule.inclusion (roots_domain a))).codRestrict _
    (roots_shift_mem a)

private def normalized (a : ℂ) : rootSpace a →ₗ[ℂ] (Fin (Arithmetic.XiOrder a) → ℂ) :=
  LinearMap.pi fun i => (↑(i.val.factorial):ℂ)⁻¹ • (LinearMap.proj i).comp (coordinates a)

private theorem fact_ne (i : ℕ) : (↑i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i

private theorem normalized_apply {a : ℂ} (ha : a ∈ Arithmetic.XiZeros) (x : rootSpace a)
    (i : Fin (Arithmetic.XiOrder a)) :
    normalized a x i = (↑(i.val.factorial):ℂ)⁻¹ * J ha i x.val := rfl

/-- Factorial-normalized jet coordinates give the single nilpotent
shift block for G − a on its root space. -/
theorem single_block {w a : ℂ} {hw : 1 < w.im} (hF : IndexZero w hw)
    (ha : a ∈ Arithmetic.XiZeros) :
    ∃ e : rootSpace a ≃ₗ[ℂ] (Fin (Arithmetic.XiOrder a) → ℂ),
      ∀ x i, e (rootShift a x) i =
        if i.val = 0 then 0 else e x ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩ := by
  have hinj : Function.Injective (normalized a) := by
    intro x y hxy
    apply coordinates_injective a
    funext i
    exact mul_left_cancel₀ (inv_ne_zero (fact_ne _)) (congrFun hxy i)
  have hsurj : Function.Surjective (normalized a) := by
    intro f
    obtain ⟨x,hx⟩ := coordinates_surjective hF ha (fun i => (↑(i.val.factorial):ℂ)*f i)
    refine ⟨x,funext fun i => ?_⟩
    rw [normalized_apply ha]
    change (↑(i.val.factorial):ℂ)⁻¹*coordinates a x i = f i
    rw [congrFun hx i,← mul_assoc,inv_mul_cancel₀ (fact_ne _),one_mul]
  refine ⟨LinearEquiv.ofBijective (normalized a) ⟨hinj,hsurj⟩,fun x i => ?_⟩
  change normalized a (rootShift a x) i =
    if i.val = 0 then 0 else normalized a x ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩
  rw [normalized_apply ha]
  have ee := jet_shift_same ha i.isLt ⟨x.val,roots_domain a x.property⟩
  change J ha i (rootShift a x).val =
    (i.val:ℂ)*J ha ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩ x.val at ee
  rw [ee]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [normalized_apply ha]
    have hf : (↑(i.val.factorial):ℂ) = (i.val:ℂ)*(↑((i.val-1).factorial):ℂ) := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp [hj,Nat.factorial_succ]
    rw [hf,mul_inv_rev,← mul_assoc, mul_assoc ((↑((i.val-1).factorial):ℂ)⁻¹),
      inv_mul_cancel₀ (by exact_mod_cast h),mul_one]

/-- Bounded two-sided inverse of the shifted generator with its actual
operator domain. -/
def IsResolvent (a : ℂ) : Prop :=
  ∃ L : Space →L[ℂ] Space,
    (∀ y, ∃ hy : L y ∈ (shift a).domain, shift a ⟨L y,hy⟩ = y) ∧
    (∀ x : (shift a).domain, L (shift a x) = x.val)

theorem resolvent_off {w a : ℂ} {hw : 1 < w.im} (hF : IndexZero w hw)
    (ha : a ∉ Arithmetic.XiZeros) : IsResolvent a := by
  let B := pencil w hw a
  have hk : B.ker = ⊥ := by
    rw [pencil_ker hw a]
    exact bot_unique ((le_iSup (rootAt a) 1).trans_eq (rootSpace_off ha))
  let _ : FiniteDimensional ℂ (Space ⧸ B.range) := hF.finiteCoker a
  have hdim : Module.finrank ℂ (Space ⧸ B.range) = 0 := by
    have h := hF.balanced a
    change Module.finrank ℂ B.ker = Module.finrank ℂ (Space ⧸ B.range) at h
    rw [hk] at h
    simpa using h.symm
  have hs : B.range = ⊤ := by
    let _ : Subsingleton (Space ⧸ B.range) := (Module.finrank_eq_zero_iff_of_free ℂ _).mp hdim
    apply top_unique
    intro x _
    exact (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
  let e := ContinuousLinearEquiv.ofBijective B hk hs
  let L := D Theta.K w hw ∘L e.symm.toContinuousLinearMap
  refine ⟨L,fun y => ⟨D_mem_domain hw (e.symm y),?_⟩,fun x => ?_⟩
  · change shift a ⟨D Theta.K w hw (e.symm y),_⟩ = y
    exact (pencil_shift_D hw a _).trans (e.apply_symm_apply y)
  · let t : domain Theta.K := x
    have he : shift a x = e (G Theta.K t-w • t.val) := by
      exact (congrArg (shift a) (Subtype.ext (D_G hw t).symm)).trans (pencil_shift_D hw a _)
    change D Theta.K w hw (e.symm (shift a x)) = _
    rw [he,e.symm_apply_apply]
    exact D_G hw t

/-- The actual resolvent set is exactly the complement of the Xi zeros
under index zero for the bounded pencil. -/
theorem isResolvent_iff {w a : ℂ} {hw : 1 < w.im} (hF : IndexZero w hw) :
    IsResolvent a ↔ a ∉ Arithmetic.XiZeros := by
  refine ⟨?_,resolvent_off hF⟩
  rintro ⟨L,hL,_⟩ ha
  have hsurj : Function.Surjective ((shift a).toFun) := fun y => by
    obtain ⟨hy,he⟩ := hL y
    exact ⟨⟨L y,hy⟩,he⟩
  apply head_ne_zero ha
  apply LinearMap.ext
  intro y
  change headJet ha y = 0
  obtain ⟨x,rfl⟩ := hsurj y
  exact range_le_head ha ⟨x,rfl⟩

theorem spectrum_eq {w : ℂ} {hw : 1 < w.im} (hF : IndexZero w hw) :
    {a : ℂ | ¬ IsResolvent a} = Arithmetic.XiZeros := by
  classical
  ext a
  simp [isResolvent_iff hF]

#check rootSpace_finrank
#check single_block
#check isResolvent_iff
#check spectrum_eq
#print axioms rootSpace_finrank
#print axioms single_block
#print axioms isResolvent_iff
#print axioms spectrum_eq
#check pencil_ker
#check pencil_range
#check range_and_eigen
#print axioms pencil_ker
#print axioms pencil_range
#print axioms range_and_eigen

end HilbertPolya.Spectral.Translation.OperatorLower
