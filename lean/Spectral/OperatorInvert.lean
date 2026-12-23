import Spectral.OperatorFredholm
import Spectral.OperatorSquare
import Spectral.OperatorOpposite

/-! The actual inverse of the quotient generator and its square. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorInvert
open OperatorLower OperatorRoots OperatorOpposite OperatorQuotJets

def upper : ℂ := 2*Complex.I
theorem upper_mem : 1 < upper.im := by norm_num [upper]

theorem zero_off : (0:ℂ) ∉ Arithmetic.XiZeros := by
  intro h
  change Arithmetic.Xi 0 = 0 at h
  have hp := Theta.Xi_zero_re_pos
  rw [h,Complex.zero_re] at hp
  exact (lt_irrefl _) hp

theorem zero_resolvent : IsResolvent 0 := resolvent_off (indexZero upper_mem) zero_off

private theorem pencilZero_ker : (pencil upper upper_mem 0).ker = ⊥ := by
  rw [pencil_ker]
  exact bot_unique ((le_iSup (rootAt 0) 1).trans_eq (rootSpace_off zero_off))

private theorem pencilZero_range : (pencil upper upper_mem 0).range = ⊤ := by
  rw [pencil_range,LinearMap.range_eq_top]
  obtain ⟨L,h,_⟩ := zero_resolvent
  intro y
  obtain ⟨hy,e⟩ := h y
  exact ⟨⟨L y,hy⟩,e⟩

def pencilZero : Space ≃L[ℂ] Space :=
  ContinuousLinearEquiv.ofBijective (pencil upper upper_mem 0) pencilZero_ker pencilZero_range

/-- The actual bounded inverse of G, with the pencil factor on the right. -/
def inverseG : Space →L[ℂ] Space :=
  D Theta.K upper upper_mem ∘L pencilZero.symm.toContinuousLinearMap

theorem inverseG_mem_domain (y : Space) : inverseG y ∈ domain Theta.K :=
  D_mem_domain upper_mem (pencilZero.symm y)

private theorem pencilZero_D (y : Space) :
    G Theta.K ⟨D Theta.K upper upper_mem y,D_mem_domain upper_mem y⟩ = pencilZero y := by
  have h := G_D (K := Theta.K) upper_mem y
  rw [sub_eq_iff_eq_add] at h
  simpa [pencilZero,ContinuousLinearEquiv.coe_ofBijective,pencil] using h

theorem G_inverseG (y : Space) :
    G Theta.K ⟨inverseG y,inverseG_mem_domain y⟩ = y :=
  (pencilZero_D (pencilZero.symm y)).trans (pencilZero.apply_symm_apply y)

theorem inverseG_G (x : domain Theta.K) : inverseG (G Theta.K x) = x.val := by
  have hD := D_G upper_mem x
  have e : pencilZero (G Theta.K x-upper • x.val) = G Theta.K x :=
    (pencilZero_D _).symm.trans (congrArg (G Theta.K) (Subtype.ext hD))
  change D Theta.K upper upper_mem (pencilZero.symm (G Theta.K x)) = _
  rw [← e,pencilZero.symm_apply_apply]
  exact hD

private theorem pencilZero_comm (x : Space) :
    pencilZero (D Theta.K upper upper_mem x) = D Theta.K upper upper_mem (pencilZero x) := by
  change pencil upper upper_mem 0 (D Theta.K upper upper_mem x) =
    D Theta.K upper upper_mem (pencil upper upper_mem 0 x)
  simp [pencil]

/-- Commuting the pencil inverse makes the Hilbert–Schmidt ideal estimate
a direct norm domination on the existing quotient basis. -/
theorem inverseG_factor (x : Space) :
    inverseG x = pencilZero.symm (D Theta.K upper upper_mem x) := by
  apply pencilZero.injective
  change pencilZero (D Theta.K upper upper_mem (pencilZero.symm x)) =
    pencilZero (pencilZero.symm (D Theta.K upper upper_mem x))
  rw [pencilZero_comm,pencilZero.apply_symm_apply,pencilZero.apply_symm_apply]

theorem hilbertSchmidt_inverseG :
    Summable fun n =>
      ‖inverseG (Blaschke.quotientBasis Enumerate.nodes Enumerate.nodes_spec n)‖^2 := by
  let B := pencilZero.symm.toContinuousLinearMap
  have hD := Blaschke.hilbertSchmidt_D Enumerate.nodes Enumerate.nodes_spec upper_mem
  refine ((hD.mul_left (‖B‖^2))).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
  rw [← mul_pow,inverseG_factor]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2

/-- The two inverse applications take values in the actual square domain. -/
def squareLift (y : Space) : squareDomain Theta.K :=
  ⟨⟨inverseG (inverseG y),inverseG_mem_domain _⟩, by
    change G Theta.K ⟨inverseG (inverseG y),inverseG_mem_domain _⟩ ∈ domain Theta.K
    rw [G_inverseG]
    exact inverseG_mem_domain y⟩

theorem G2_squareLift (y : Space) : G2 Theta.K (squareLift y) = y := by
  change G Theta.K ⟨G Theta.K ⟨inverseG (inverseG y),inverseG_mem_domain _⟩,_⟩ = y
  exact (congrArg (G Theta.K) (Subtype.ext (G_inverseG (inverseG y)))).trans (G_inverseG y)

theorem inverseG_squared_left (x : squareDomain Theta.K) :
    inverseG (inverseG (G2 Theta.K x)) = x.val.val := by
  change inverseG (inverseG (G Theta.K ⟨G Theta.K x.val,x.property⟩)) = _
  exact (congrArg inverseG (inverseG_G ⟨G Theta.K x.val,x.property⟩)).trans (inverseG_G x.val)

theorem G2_bijective : Function.Bijective (G2 Theta.K) := by
  refine ⟨fun x y h => ?_,fun y => ⟨squareLift y,G2_squareLift y⟩⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (inverseG_squared_left x).symm.trans
    ((congrArg (fun t => inverseG (inverseG t)) h).trans (inverseG_squared_left y))

theorem correction_bijective : Function.Bijective (correction Theta.reflect_K) :=
  (G2_bijective_iff Theta.reflect_K).mp G2_bijective

/-- The actual bounded inverse of 1 − 4S, in the interface of OperatorSquare. -/
def correctionEquiv : Space ≃L[ℂ] Space :=
  ContinuousLinearEquiv.ofBijective (correction Theta.reflect_K)
    (LinearMap.ker_eq_bot.mpr correction_bijective.injective)
    (LinearMap.range_eq_top.mpr correction_bijective.surjective)

def correctionInverse : CorrectionInverse Theta.reflect_K where
  inv := correctionEquiv.symm.toContinuousLinearMap
  left := correctionEquiv.symm_apply_apply
  right := correctionEquiv.apply_symm_apply

def inverseSquare : Space →L[ℂ] Space := correctionInverse.inverseSquare

theorem inverseSquare_eq (y : Space) : inverseSquare y = inverseG (inverseG y) := by
  obtain ⟨x,hx,hG⟩ := correctionInverse.inverseSquare_right y
  exact hx.symm.trans ((inverseG_squared_left x).symm.trans (congrArg (fun t => inverseG (inverseG t)) hG))

/-- The actual unconditional even inverse-square map. -/
def evenInverseSquare : evenPart Theta.reflect_K →L[ℂ] evenPart Theta.reflect_K :=
  correctionInverse.evenInverseSquare

theorem evenInverseSquare_val (x : evenPart Theta.reflect_K) :
    (evenInverseSquare x).val = inverseSquare x.val := rfl

theorem evenInverseSquare_spec :
    (∀ y : evenPart Theta.reflect_K, ∃ x : squareDomain Theta.K,
      x.val.val = (evenInverseSquare y).val ∧ G2 Theta.K x = y.val) ∧
    (∀ (x : squareDomain Theta.K) (hx : G2 Theta.K x ∈ evenPart Theta.reflect_K),
      (evenInverseSquare ⟨G2 Theta.K x,hx⟩).val = x.val.val) :=
  Theta.evenInverseSquare_spec correctionInverse

private theorem opposite_ne {s : ℂ} (hs : s ≠ 0) : s ≠ -s := by
  intro h
  apply hs
  linear_combination (1/2:ℂ)*h

theorem roots_disjoint {s : ℂ} (hs : s ≠ 0) :
    Disjoint (rootSpace s) (rootSpace (-s)) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  apply actualJet_separates x 0
  intro a ha j hj
  rw [map_zero]
  by_cases h : a = s
  · subst a
    exact jet_rootSpace_off ha (opposite_ne hs) hy hj
  · exact jet_rootSpace_off ha h hx hj

/-- The even part of the algebraic sum of the two opposite root spaces. -/
def pairedEven (s : ℂ) : Submodule ℂ Space :=
  (rootSpace s ⊔ rootSpace (-s)) ⊓ evenPart Theta.reflect_K

private def pairMap (s : ℂ) : rootSpace s →ₗ[ℂ] pairedEven s where
  toFun x := ⟨x.val+rho x.val,⟨(rootSpace s ⊔ rootSpace (-s)).add_mem
    (Submodule.mem_sup_left x.property)
    (Submodule.mem_sup_right ((reflect_rootSpace_iff s x.val).mpr x.property)),
    (mem_evenPart Theta.reflect_K _).mpr (by
      change rho (x.val+rho x.val) = _
      rw [map_add,rho_twice,add_comm])⟩⟩
  map_add' x y := Subtype.ext (by
    change x.val+y.val+rho (x.val+y.val) = (x.val+rho x.val)+(y.val+rho y.val)
    rw [map_add]
    abel)
  map_smul' c x := Subtype.ext (by
    change c • x.val+rho (c • x.val) = c • (x.val+rho x.val)
    rw [map_smul,smul_add])

private theorem pairMap_bijective {s : ℂ} (hs : s ≠ 0) : Function.Bijective (pairMap s) := by
  have hd := Submodule.disjoint_def.mp (roots_disjoint hs)
  constructor
  · intro x y h
    have e : x.val+rho x.val = y.val+rho y.val := congrArg Subtype.val h
    have e' : x.val-y.val = rho (y.val-x.val) := by
      rw [map_sub]
      rw [sub_eq_sub_iff_add_eq_add]
      exact e.trans (add_comm _ _)
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact hd _ ((rootSpace s).sub_mem x.property y.property)
      (e' ▸ (reflect_rootSpace_iff s _).mpr ((rootSpace s).sub_mem y.property x.property))
  · intro z
    obtain ⟨p,hp,m,hm,e⟩ := Submodule.mem_sup.mp z.property.1
    have hz : rho z.val = z.val := (mem_evenPart Theta.reflect_K _).mp z.property.2
    have he : rho p+rho m = p+m := by
      rw [← map_add,e]
      exact hz
    have hr : rho m ∈ rootSpace s := by
      simpa only [neg_neg] using (reflect_rootSpace_iff (-s) m).mpr hm
    have he' : rho m-p = m-rho p := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm (rho m) (rho p),add_comm m p] using he
    have hm' : m = rho p := by
      apply sub_eq_zero.mp
      exact he'.symm.trans (hd _ ((rootSpace s).sub_mem hr hp)
        (he' ▸ (rootSpace (-s)).sub_mem hm ((reflect_rootSpace_iff s p).mpr hp)))
    refine ⟨⟨p,hp⟩,Subtype.ext ?_⟩
    change p+rho p = z.val
    simpa only [hm'] using e

/-- Pairing x with its reflection identifies one root space with the even
part of the sum. This algebraic equivalence needs only s ≠ 0. -/
def evenPair {s : ℂ} (hs : s ≠ 0) : rootSpace s ≃ₗ[ℂ] pairedEven s :=
  LinearEquiv.ofBijective (pairMap s) (pairMap_bijective hs)

theorem evenPair_val {s : ℂ} (hs : s ≠ 0) (x : rootSpace s) :
    (evenPair hs x).val = x.val+rho x.val := rfl

theorem pairedEven_finrank {s : ℂ} (hs : s ≠ 0) :
    Module.finrank ℂ (pairedEven s) = Module.finrank ℂ (rootSpace s) :=
  (evenPair hs).symm.finrank_eq

private theorem inverseG_onRoot (s : ℂ) (x : rootSpace s) :
    inverseG (onRoot s x).val = x.val := by
  rw [onRoot_val,inverseG_G]

private theorem onRoot_bijective (s : ℂ) : Function.Bijective (onRoot s) := by
  let _ : FiniteDimensional ℂ (rootSpace s) := rootSpace_finite s
  have hi : Function.Injective (onRoot s) := by
    intro x y h
    apply Subtype.ext
    exact (inverseG_onRoot s x).symm.trans
      ((congrArg (fun t : rootSpace s => inverseG t.val) h).trans (inverseG_onRoot s y))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def rootGEquiv (s : ℂ) : rootSpace s ≃ₗ[ℂ] rootSpace s :=
  LinearEquiv.ofBijective (onRoot s) (onRoot_bijective s)

theorem rootGEquiv_symm_val (s : ℂ) (x : rootSpace s) :
    ((rootGEquiv s).symm x).val = inverseG x.val := by
  have e := inverseG_onRoot s ((rootGEquiv s).symm x)
  change inverseG ((rootGEquiv s) ((rootGEquiv s).symm x)).val = _ at e
  rw [LinearEquiv.apply_symm_apply] at e
  exact e.symm

def rootInverseSquare (s : ℂ) : rootSpace s ≃ₗ[ℂ] rootSpace s :=
  (rootGEquiv s).symm.trans (rootGEquiv s).symm

theorem rootInverseSquare_val (s : ℂ) (x : rootSpace s) :
    (rootInverseSquare s x).val = inverseSquare x.val := by
  change ((rootGEquiv s).symm ((rootGEquiv s).symm x)).val = _
  rw [rootGEquiv_symm_val,rootGEquiv_symm_val,inverseSquare_eq]

/-- The pairing intertwines the actual even inverse-square map with
the inverse square restricted to one of the opposite root spaces. -/
theorem evenPair_intertwine {s : ℂ} (hs : s ≠ 0) (x : rootSpace s) :
    (evenInverseSquare ⟨(evenPair hs x).val,(evenPair hs x).property.2⟩).val =
      (evenPair hs (rootInverseSquare s x)).val := by
  rw [evenInverseSquare_val,evenPair_val,evenPair_val,rootInverseSquare_val,map_add]
  exact congrArg (inverseSquare x.val + ·) (correctionInverse.inverseSquare_reflect x.val)

/-- The eigenvalue of the inverse square corresponding to s. -/
def inverseValue (s : ℂ) : ℂ := s⁻¹*s⁻¹

private theorem inverseValue_neg (s : ℂ) : inverseValue (-s) = inverseValue s := by
  simp [inverseValue]

private theorem inverseValue_ne {s t : ℂ} (h₁ : t ≠ s) (h₂ : t ≠ -s) :
    inverseValue t ≠ inverseValue s := by
  intro e
  have h : (t⁻¹-s⁻¹)*(t⁻¹+s⁻¹) = 0 := by
    change t⁻¹*t⁻¹ = s⁻¹*s⁻¹ at e
    calc
      _ = t⁻¹*t⁻¹ - s⁻¹*s⁻¹ := by ring
      _ = 0 := sub_eq_zero.mpr e
  rcases mul_eq_zero.mp h with h | h
  · exact h₁ (by simpa using congrArg (fun z : ℂ => z⁻¹) (sub_eq_zero.mp h))
  · have h' : t⁻¹ = (-s)⁻¹ := by simpa using eq_neg_of_add_eq_zero_left h
    exact h₂ (by simpa using congrArg (fun z : ℂ => z⁻¹) h')

private theorem jet_inverseG {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) (x : Space)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s)
    (low : ∀ i < j, ∀ hi : i < Arithmetic.XiOrder s, actualJet hs hi x = 0) :
    actualJet hs hj (inverseG x) = s⁻¹ * actualJet hs hj x := by
  have hs0 : s ≠ 0 := fun e => zero_off (e ▸ hs)
  have hmain : s * actualJet hs hj (inverseG x) = actualJet hs hj x := by
    have e := actualJet_G hs hj ⟨inverseG x,inverseG_mem_domain x⟩
    rw [G_inverseG] at e
    change actualJet hs hj x = s * actualJet hs hj (inverseG x) +
      (j:ℂ)*actualJet hs ((Nat.sub_le j 1).trans_lt hj) (inverseG x) at e
    induction j with
    | zero => simpa using e.symm
    | succ j ih =>
      have hj' : j < Arithmetic.XiOrder s := Nat.lt_of_succ_lt hj
      have hL : ∀ i < j, ∀ hi : i < Arithmetic.XiOrder s, actualJet hs hi x = 0 :=
        fun i hi hix => low i (hi.trans (Nat.lt_succ_self j)) hix
      have eh := actualJet_G hs hj' ⟨inverseG x,inverseG_mem_domain x⟩
      rw [G_inverseG] at eh
      have hz := ih hj' hL eh
      have hz' : actualJet hs hj' (inverseG x) = 0 :=
        (mul_eq_zero.mp (hz.trans (low j (Nat.lt_succ_self j) hj'))).resolve_left hs0
      simpa only [Nat.succ_sub_one,hz',mul_zero,add_zero] using e.symm
  rw [← hmain,← mul_assoc,inv_mul_cancel₀ hs0,one_mul]

private theorem jet_inverseSquare {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) (x : Space)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s)
    (low : ∀ i < j, ∀ hi : i < Arithmetic.XiOrder s, actualJet hs hi x = 0) :
    actualJet hs hj (inverseSquare x) = inverseValue s * actualJet hs hj x := by
  have low' (i : ℕ) (hi : i < j) (hix : i < Arithmetic.XiOrder s) :
      actualJet hs hix (inverseG x) = 0 := by
    rw [jet_inverseG hs x hix (fun k hk => low k (hk.trans hi)),low i hi hix,mul_zero]
  rw [inverseSquare_eq,jet_inverseG hs (inverseG x) hj low',jet_inverseG hs x hj low]
  exact (mul_assoc _ _ _).symm

/-- The shifted bounded inverse square and its algebraic power kernels. -/
def sqOffset (μ : ℂ) : Module.End ℂ Space := inverseSquare.toLinearMap - μ • LinearMap.id

def squareRootAt (μ : ℂ) (n : ℕ) : Submodule ℂ Space := (sqOffset μ ^ n).ker

def squareRootSpace (μ : ℂ) : Submodule ℂ Space := ⨆ n, squareRootAt μ n

private theorem mem_squareRootAt_succ (μ : ℂ) (n : ℕ) (x : Space) :
    x ∈ squareRootAt μ (n+1) ↔ sqOffset μ x ∈ squareRootAt μ n := by
  simp only [squareRootAt,LinearMap.mem_ker,pow_succ,Module.End.mul_apply]

private theorem squareRootAt_mono (μ : ℂ) : Monotone (squareRootAt μ) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    have hzero : squareRootAt μ 0 = ⊥ := by
      change (LinearMap.id : Module.End ℂ Space).ker = ⊥
      exact LinearMap.ker_id
    rw [hzero]
    exact bot_le
  | succ n ih =>
    intro x hx
    exact (mem_squareRootAt_succ μ (n+1) x).mpr (ih ((mem_squareRootAt_succ μ n x).mp hx))

theorem mem_squareRootSpace (μ : ℂ) (x : Space) :
    x ∈ squareRootSpace μ ↔ ∃ n, (sqOffset μ ^ n) x = 0 := by
  rw [squareRootSpace,Submodule.mem_iSup_of_directed _ (squareRootAt_mono μ).directed_le]
  simp only [squareRootAt,LinearMap.mem_ker]

private theorem jet_sqOffset {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) (μ : ℂ) (x : Space)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s)
    (low : ∀ i < j, ∀ hi : i < Arithmetic.XiOrder s, actualJet hs hi x = 0) :
    actualJet hs hj (sqOffset μ x) = (inverseValue s-μ) * actualJet hs hj x := by
  change actualJet hs hj (inverseSquare x-μ • x) = _
  rw [map_sub,map_smul,jet_inverseSquare hs x hj low,sub_mul]
  rfl

private theorem jet_square_root_off {μ s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    (hne : inverseValue s ≠ μ) {n : ℕ} {x : Space} (hx : x ∈ squareRootAt μ n)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) : actualJet hs hj x = 0 := by
  induction n generalizing x j with
  | zero =>
    have hx0 : x = 0 := by simpa [squareRootAt] using hx
    rw [hx0,map_zero]
  | succ n ih =>
    have hy := (mem_squareRootAt_succ μ n x).mp hx
    induction j using Nat.strong_induction_on with
    | h j ihj =>
      have e := jet_sqOffset hs μ x hj (fun i hi hij => ihj i hi hij)
      rw [ih hy hj] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr hne)

private def localOffset (s : ℂ) : Module.End ℂ (rootSpace s) :=
  (rootInverseSquare s).toLinearMap - inverseValue s • LinearMap.id

private theorem localOffset_val (s : ℂ) (x : rootSpace s) :
    (localOffset s x).val = sqOffset (inverseValue s) x.val := by
  change (rootInverseSquare s x).val - inverseValue s • x.val =
    inverseSquare x.val - inverseValue s • x.val
  rw [rootInverseSquare_val]

private theorem localOffset_pow_val (s : ℂ) (n : ℕ) (x : rootSpace s) :
    ((localOffset s ^ n) x).val = (sqOffset (inverseValue s) ^ n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ',Module.End.mul_apply,localOffset_val,ih]

private theorem localOffset_low {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    (x : rootSpace s) (n : ℕ) {j : ℕ} (hj : j < Arithmetic.XiOrder s) (hjn : j < n) :
    actualJet hs hj ((localOffset s ^ n) x).val = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply,localOffset_val]
    rw [jet_sqOffset hs (inverseValue s) _ hj (fun i hi hij => ih hij (by omega)),sub_self,zero_mul]

private theorem root_le_squareRoot {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) :
    rootSpace s ≤ squareRootSpace (inverseValue s) := by
  intro x hx
  rw [mem_squareRootSpace]
  let y : rootSpace s := ⟨x,hx⟩
  let n := Arithmetic.XiOrder s
  have hy : ((localOffset s ^ n) y).val = 0 := by
    apply actualJet_separates _ 0
    intro t ht j hj
    rw [map_zero]
    by_cases e : t = s
    · subst t
      exact localOffset_low hs y n hj hj
    · exact jet_rootSpace_off ht e ((localOffset s ^ n) y).property hj
  exact ⟨n,(localOffset_pow_val s n y).symm.trans hy⟩

/-- All generalized vectors of the actual inverse square at s⁻² come
from the two opposite generator root spaces. -/
theorem squareRootSpace_pair {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) :
    squareRootSpace (inverseValue s) = rootSpace s ⊔ rootSpace (-s) := by
  have hs0 : s ≠ 0 := fun e => zero_off (e ▸ hs)
  have hm : -s ∈ Arithmetic.XiZeros := (Arithmetic.XiZeros_neg s hs).1
  apply le_antisymm _ (sup_le (root_le_squareRoot hs) (by
    simpa only [inverseValue_neg] using root_le_squareRoot hm))
  intro x hx
  obtain ⟨n,hn⟩ := (mem_squareRootSpace _ x).mp hx
  have hkn : x ∈ squareRootAt (inverseValue s) n := hn
  obtain ⟨p,hp⟩ := coordinates_surjective (indexZero upper_mem) hs
    (fun j => actualJet hs j.isLt x)
  obtain ⟨q,hq⟩ := coordinates_surjective (indexZero upper_mem) hm
    (fun j => actualJet hm j.isLt x)
  have eq : x = p.val+q.val := by
    apply actualJet_separates
    intro t ht j hj
    rw [map_add]
    by_cases htP : t = s
    · subst t
      rw [jet_rootSpace_off ht (opposite_ne hs0) q.property hj,add_zero]
      exact (congrFun hp ⟨j,hj⟩).symm
    · by_cases htM : t = -s
      · subst t
        have hne : -s ≠ s := (opposite_ne hs0).symm
        rw [jet_rootSpace_off ht hne p.property hj,zero_add]
        exact (congrFun hq ⟨j,hj⟩).symm
      · rw [jet_rootSpace_off ht htP p.property hj,jet_rootSpace_off ht htM q.property hj,add_zero]
        exact jet_square_root_off ht (inverseValue_ne htP htM) hkn hj
  rw [eq]
  exact (rootSpace s ⊔ rootSpace (-s)).add_mem
    (Submodule.mem_sup_left p.property) (Submodule.mem_sup_right q.property)

def evenOffset (μ : ℂ) : Module.End ℂ (evenPart Theta.reflect_K) :=
  evenInverseSquare.toLinearMap - μ • LinearMap.id

private theorem evenOffset_pow_val (μ : ℂ) (n : ℕ) (x : evenPart Theta.reflect_K) :
    ((evenOffset μ ^ n) x).val = (sqOffset μ ^ n) x.val := by
  have he (y : evenPart Theta.reflect_K) : (evenOffset μ y).val = sqOffset μ y.val := rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ',Module.End.mul_apply,he,ih]

theorem even_generalized_iff {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    (x : evenPart Theta.reflect_K) :
    (∃ n, (evenOffset (inverseValue s) ^ n) x = 0) ↔ x.val ∈ pairedEven s := by
  have hx : x.val ∈ pairedEven s ↔ x.val ∈ squareRootSpace (inverseValue s) := by
    rw [squareRootSpace_pair hs]
    exact ⟨fun h => h.1,fun h => ⟨h,x.property⟩⟩
  rw [hx,mem_squareRootSpace]
  exact exists_congr fun n => ⟨fun h => (evenOffset_pow_val _ _ _).symm.trans
    (congrArg Subtype.val h),fun h => Subtype.ext ((evenOffset_pow_val _ _ _).trans h)⟩

theorem even_generalized_off {μ : ℂ}
    (hμ : ∀ s ∈ Arithmetic.XiZeros, inverseValue s ≠ μ)
    (x : evenPart Theta.reflect_K) (n : ℕ) (hx : (evenOffset μ ^ n) x = 0) : x = 0 := by
  apply Subtype.ext
  apply actualJet_separates _ 0
  intro t ht j hj
  rw [map_zero]
  have h : x.val ∈ squareRootAt μ n := (evenOffset_pow_val μ n x).symm.trans
    (congrArg Subtype.val hx)
  exact jet_square_root_off ht (hμ t ht) h hj

theorem pairedEven_order {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) :
    Module.finrank ℂ (pairedEven s) = Arithmetic.XiOrder s := by
  rw [pairedEven_finrank (fun e => zero_off (e ▸ hs)),rootSpace_finrank (indexZero upper_mem) hs]

private theorem jet_inverseG_next {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) (x : Space)
    {j : ℕ} (hj : j+1 < Arithmetic.XiOrder s) :
    actualJet hs hj (inverseG x) = s⁻¹ *
      (actualJet hs hj x - (↑(j+1 : ℕ):ℂ) *
        actualJet hs (Nat.lt_of_succ_lt hj) (inverseG x)) := by
  have hs0 : s ≠ 0 := fun e => zero_off (e ▸ hs)
  have e := actualJet_G hs hj ⟨inverseG x,inverseG_mem_domain x⟩
  rw [G_inverseG] at e
  change actualJet hs hj x = s * actualJet hs hj (inverseG x) +
    (↑(j+1 : ℕ):ℂ) * actualJet hs (Nat.lt_of_succ_lt hj) (inverseG x) at e
  rw [e,add_sub_cancel_right,← mul_assoc,inv_mul_cancel₀ hs0,one_mul]

private theorem jet_localOffset_next {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) (x : rootSpace s)
    {j : ℕ} (hj : j+1 < Arithmetic.XiOrder s)
    (low : ∀ i < j, ∀ hi : i < Arithmetic.XiOrder s, actualJet hs hi x.val = 0) :
    actualJet hs hj (localOffset s x).val =
      (-2*(↑(j+1 : ℕ):ℂ)*s⁻¹*s⁻¹*s⁻¹) * actualJet hs (Nat.lt_of_succ_lt hj) x.val := by
  have low' (i : ℕ) (hi : i < j) (hix : i < Arithmetic.XiOrder s) :
      actualJet hs hix (inverseG x.val) = 0 := by
    rw [jet_inverseG hs x.val hix (fun k hk => low k (hk.trans hi)),low i hi hix,mul_zero]
  rw [localOffset_val]
  change actualJet hs hj (inverseSquare x.val - inverseValue s • x.val) = _
  rw [map_sub,map_smul,inverseSquare_eq,jet_inverseG_next hs (inverseG x.val) hj,
    jet_inverseG hs (inverseG x.val) (Nat.lt_of_succ_lt hj) low',
    jet_inverseG_next hs x.val hj,jet_inverseG hs x.val (Nat.lt_of_succ_lt hj) low]
  change _ - inverseValue s * actualJet hs hj x.val = _
  unfold inverseValue
  ring

private theorem localOffset_nonzero {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    (x : rootSpace s) {n : ℕ} (hn : n < Arithmetic.XiOrder s)
    (hx : actualJet hs ((Arithmetic.XiOrder_pos_iff s).mpr hs) x.val ≠ 0) :
    actualJet hs hn ((localOffset s ^ n) x).val ≠ 0 := by
  have hs0 : s ≠ 0 := fun e => zero_off (e ▸ hs)
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    simp only [pow_succ',Module.End.mul_apply]
    rw [jet_localOffset_next hs _ hn (fun i hi hij => localOffset_low hs x n hij hi)]
    have hn0 : (↑(n+1 : ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hi : s⁻¹ ≠ 0 := inv_ne_zero hs0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) hn0) hi) hi) hi) (ih (Nat.lt_of_succ_lt hn))

/-- The restriction to the paired even space has nilpotency index exactly the Xi order. -/
theorem even_chain_length {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) (n : ℕ) :
    (∀ x : evenPart Theta.reflect_K, x.val ∈ pairedEven s →
      (evenOffset (inverseValue s) ^ n) x = 0) ↔ Arithmetic.XiOrder s ≤ n := by
  have hs0 : s ≠ 0 := fun e => zero_off (e ▸ hs)
  let f : rootSpace s → evenPart Theta.reflect_K :=
    fun y => ⟨(evenPair hs0 y).val,(evenPair hs0 y).property.2⟩
  have hf (y : rootSpace s) : (f y).val ∈ pairedEven s := (evenPair hs0 y).property
  have hf0 (y : rootSpace s) : f y = 0 ↔ y = 0 := by
    constructor
    · intro h
      apply (evenPair hs0).injective
      exact Subtype.ext (by simpa [f] using congrArg Subtype.val h)
    · rintro rfl
      exact Subtype.ext (by simp [f])
  have hstep (y : rootSpace s) : evenOffset (inverseValue s) (f y) = f (localOffset s y) := by
    apply Subtype.ext
    have e := evenPair_intertwine hs0 y
    change (evenInverseSquare (f y)).val - inverseValue s • (evenPair hs0 y).val =
      (evenPair hs0 (rootInverseSquare s y - inverseValue s • y)).val
    rw [map_sub,map_smul]
    exact congrArg (· - inverseValue s • (evenPair hs0 y).val) e
  have hpow (k : ℕ) (y : rootSpace s) :
      (evenOffset (inverseValue s) ^ k) (f y) = f ((localOffset s ^ k) y) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [pow_succ',Module.End.mul_apply,ih,hstep]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨y,hy⟩ := coordinates_surjective (indexZero upper_mem) hs (fun _ => 1)
    have hstart : actualJet hs ((Arithmetic.XiOrder_pos_iff s).mpr hs) y.val ≠ 0 := by
      change coordinates s y ⟨0,(Arithmetic.XiOrder_pos_iff s).mpr hs⟩ ≠ 0
      rw [hy]
      exact one_ne_zero
    have hy0 : (localOffset s ^ n) y = 0 :=
      (hf0 _).mp ((hpow n y).symm.trans (h (f y) (hf y)))
    exact localOffset_nonzero hs y hn hstart (by rw [hy0]; exact map_zero _)
  · intro hn x hx
    obtain ⟨y,hy⟩ := (evenPair hs0).surjective ⟨x.val,hx⟩
    have hxy : f y = x := Subtype.ext (congrArg (fun z : pairedEven s => z.val) hy)
    rw [← hxy,hpow]
    apply (hf0 _).mpr
    apply Subtype.ext
    apply actualJet_separates _ 0
    intro t ht j hj
    rw [map_zero]
    by_cases e : t = s
    · subst t
      exact localOffset_low hs y n hj (hj.trans_le hn)
    · exact jet_rootSpace_off ht e ((localOffset s ^ n) y).property hj

#check squareRootSpace_pair
#check even_generalized_iff
#check even_generalized_off
#check pairedEven_order
#check even_chain_length
#print axioms squareRootSpace_pair
#print axioms even_generalized_iff
#print axioms even_generalized_off
#print axioms pairedEven_order
#print axioms even_chain_length

#check roots_disjoint
#check evenPair
#check pairedEven_finrank
#check rootInverseSquare_val
#check evenPair_intertwine
#print axioms roots_disjoint
#print axioms evenPair
#print axioms pairedEven_finrank
#print axioms rootInverseSquare_val
#print axioms evenPair_intertwine

#check G_inverseG
#check inverseG_G
#check hilbertSchmidt_inverseG
#check G2_bijective
#check correctionInverse
#check inverseSquare_eq
#check evenInverseSquare_spec
#print axioms G_inverseG
#print axioms inverseG_G
#print axioms hilbertSchmidt_inverseG
#print axioms G2_bijective
#print axioms correctionInverse
#print axioms inverseSquare_eq
#print axioms evenInverseSquare_spec

end HilbertPolya.Spectral.Translation.OperatorInvert
