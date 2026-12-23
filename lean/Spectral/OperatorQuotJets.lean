import Spectral.OperatorInner
import Spectral.OperatorGenerator
import Spectral.OperatorOrbit

/-! Continuous Fourier jet coordinates on the actual translation quotient. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorQuotJets
open scoped Topology ComplexConjugate InnerProductSpace

/-- The positive criterion whose negation occurs in the endpoint obstruction. -/
def Criterion : Prop :=
  ∀ g : X, g ∈ I Theta.K ↔ ∀ s ∈ Arithmetic.XiZeros, ∀ j < Arithmetic.XiOrder s,
    iteratedDeriv j (fourier g) s = 0

private theorem zero_mem_strip {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) :
    |s.im| < 1 := (Arithmetic.Xi_strip s hs).trans_lt (by norm_num)

/-- The jet through order m_s-1 descends as a bounded complex-linear functional. -/
def ell (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) : Y Theta.K →L[ℂ] ℂ :=
  (I Theta.K).liftQL (jet j s (zero_mem_strip hs)) fun g hg => by
    change jet j s (zero_mem_strip hs) g = 0
    rw [jet_eq_iteratedDeriv]
    exact (h g).mp hg s hs j hj

@[simp]
theorem ell_q (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (g : X) :
    ell h hs hj (q Theta.K g) = iteratedDeriv j (fourier g) s := by
  change jet j s (zero_mem_strip hs) g = _
  exact jet_eq_iteratedDeriv _ _ _ _

theorem ell_continuous (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) : Continuous (ell h hs hj) :=
  (ell h hs hj).continuous

theorem norm_ell_le (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) :
    ‖ell h hs hj‖ ≤ ‖jet j s (zero_mem_strip hs)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  let f := (I Theta.K).quotientEquivOrthogonal y
  have e : q Theta.K f.val = y := by
    exact ((I Theta.K).quotientEquivOrthogonal_symm_eq_mk f.val f.property).symm.trans
      ((I Theta.K).quotientEquivOrthogonal.symm_apply_apply y)
  calc
    _ = ‖ell h hs hj (q Theta.K f.val)‖ := by rw [e]
    _ = ‖jet j s (zero_mem_strip hs) f.val‖ := rfl
    _ ≤ ‖jet j s (zero_mem_strip hs)‖ * ‖f.val‖ := (jet j s (zero_mem_strip hs)).le_opNorm _
    _ = _ := congrArg (‖jet j s (zero_mem_strip hs)‖ * ·)
      ((I Theta.K).quotientEquivOrthogonal.norm_map y)

theorem zero_iff (h : Criterion) (y : Y Theta.K) :
    (∀ s (hs : s ∈ Arithmetic.XiZeros) j (hj : j < Arithmetic.XiOrder s),
      ell h hs hj y = 0) ↔ y = 0 := by
  obtain ⟨g,rfl⟩ := q_surj Theta.K y
  simp only [ell_q, q_zero_iff]
  exact (h g).symm

theorem separates (h : Criterion) (y y' : Y Theta.K)
    (same : ∀ s (hs : s ∈ Arithmetic.XiZeros) j (hj : j < Arithmetic.XiOrder s),
      ell h hs hj y = ell h hs hj y') : y = y' := by
  apply sub_eq_zero.mp
  apply (zero_iff h (y-y')).mp
  intro s hs j hj
  rw [map_sub,same s hs j hj,sub_self]

/-- The translation acts on each finite jet by the binomial triangular law. -/
theorem ell_translate (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (u : ℝ) (y : Y Theta.K) :
    ell h hs hj (U Theta.K u y) =
      Complex.exp (Complex.I*(u:ℂ)*s) *
        ∑ i ∈ Finset.range (j+1),
          (j.choose i:ℂ)*(Complex.I*(u:ℂ))^i *
            ell h hs ((Nat.sub_le j i).trans_lt hj) y := by
  obtain ⟨g,rfl⟩ := q_surj Theta.K y
  rw [U_q,ell_q]
  let f (w : ℂ) := Complex.exp (Complex.I*(u:ℂ)*w)
  have ef : fourier (τ u g) = f * fourier g :=
    funext fun w => fourier_translate u g w
  have hf : ContDiffAt ℂ j f s := by dsimp [f]; fun_prop
  have hg : ContDiffAt ℂ j (fourier g) s :=
    (analyticOnNhd_fourier g s (zero_mem_strip hs)).contDiffAt
  rw [ef,iteratedDeriv_mul hf hg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f,iteratedDeriv_cexp_const_mul,ell_q]
  ring

private theorem monomial_deriv (i : ℕ) :
    HasDerivAt (fun u : ℝ => (Complex.I*(u:ℂ))^i)
      (if i = 1 then Complex.I else 0) 0 := by
  have h : HasDerivAt (fun u : ℝ => Complex.I*(u:ℂ)) Complex.I 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul Complex.I).comp_ofReal
  have hp := h.fun_pow i
  have e : (i:ℂ)*(Complex.I*((0:ℝ):ℂ))^(i-1)*Complex.I =
      (if i = 1 then Complex.I else 0) := by
    obtain (_ | _ | i) := i <;> simp
  rwa [e] at hp

/-- The continuous jets differentiate the actual quotient orbit. The term
with the lower order is multiplied by zero when the order is zero. -/
theorem ell_hasG (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) {y z : Y Theta.K} (hg : HasG y z) :
    ell h hs hj z = s*ell h hs hj y + (j:ℂ)*ell h hs ((Nat.sub_le j 1).trans_lt hj) y := by
  let A (i : ℕ) := ell h hs ((Nat.sub_le j i).trans_lt hj) y
  let P (u : ℝ) := ∑ i ∈ Finset.range (j+1),
    (j.choose i:ℂ)*(Complex.I*(u:ℂ))^i*A i
  let P' := ∑ i ∈ Finset.range (j+1),
    (j.choose i:ℂ)*(if i = 1 then Complex.I else 0)*A i
  have hP : HasDerivAt P P' 0 :=
    HasDerivAt.fun_sum (u := Finset.range (j+1)) fun i _ =>
      ((monomial_deriv i).const_mul (j.choose i:ℂ)).mul_const (A i)
  have hP0 : P 0 = ell h hs hj y := by
    unfold P
    rw [Finset.sum_eq_single 0]
    · simp [A]
    · intro i _ hi
      simp [zero_pow hi]
    · simp
  have hP' : P' = Complex.I*((j:ℂ)*A 1) := by
    unfold P'
    rw [Finset.sum_eq_single 1]
    · simp only [Nat.choose_one_right,ite_true]
      ring
    · intro i _ hi
      simp [hi]
    · intro hn
      have h0 : j = 0 := by rw [Finset.mem_range] at hn; omega
      simp [h0]
  have hE : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I*(u:ℂ)*s)) (Complex.I*s) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).const_mul Complex.I).mul_const s).cexp.comp_ofReal
  have formula : (fun u : ℝ => ell h hs hj (U Theta.K u y)) =
      fun u : ℝ => Complex.exp (Complex.I*(u:ℂ)*s)*P u := funext fun u => ell_translate h hs hj u y
  have D : HasDerivAt (fun u : ℝ => ell h hs hj (U Theta.K u y))
      (Complex.I*(s*ell h hs hj y+(j:ℂ)*A 1)) 0 := by
    rw [formula]
    convert hE.mul hP using 1
    simp [hP0,hP']
    ring
  let L := (ell h hs hj).restrictScalars ℝ
  have hL : HasDerivAt (fun u : ℝ => ell h hs hj (U Theta.K u y))
      (Complex.I*ell h hs hj z) 0 := by
    have hd := (hasDerivAt_const (0:ℝ) L).clm_apply hg
    simpa [L,smul_eq_mul] using hd
  exact mul_left_cancel₀ Complex.I_ne_zero (hL.unique D)

theorem ell_G (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (y : domain Theta.K) :
    ell h hs hj (G Theta.K y) =
      s*ell h hs hj y.val + (j:ℂ)*ell h hs ((Nat.sub_le j 1).trans_lt hj) y.val :=
  ell_hasG h hs hj (has_G y)

/-- Riesz representers for the actual quotient Hilbert structure. -/
def vector (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) : Y Theta.K :=
  (InnerProductSpace.toDual ℂ (Y Theta.K)).symm (ell h hs hj)

theorem vector_inner (h : Criterion) {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (y : Y Theta.K) :
    ⟪vector h hs hj,y⟫_ℂ = ell h hs hj y := by
  rw [← InnerProductSpace.toDual_apply_apply,vector,LinearIsometryEquiv.apply_symm_apply]

/-- The vanishing criterion makes the representing vectors jointly total. -/
theorem vector_total (h : Criterion) :
    (Submodule.span ℂ {v : Y Theta.K | ∃ (s : ℂ) (hs : s ∈ Arithmetic.XiZeros) (j : ℕ)
      (hj : j < Arithmetic.XiOrder s), v = vector h hs hj}).topologicalClosure = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro y hy
  rw [Submodule.mem_bot]
  apply (zero_iff h y).mp
  intro s hs j hj
  rw [← vector_inner h hs hj]
  exact (Submodule.mem_orthogonal _ _).mp hy _ <|
    Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨s,hs,j,hj,rfl⟩

/-- The quotient jets using the proved criterion for the actual orbit. -/
abbrev actualJet {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) : Y Theta.K →L[ℂ] ℂ :=
  ell orbit_iff_jets hs hj

@[simp]
theorem actualJet_q {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (g : X) :
    actualJet hs hj (q Theta.K g) = iteratedDeriv j (fourier g) s :=
  ell_q orbit_iff_jets hs hj g

theorem actualJet_separates (y y' : Y Theta.K)
    (same : ∀ s (hs : s ∈ Arithmetic.XiZeros) j (hj : j < Arithmetic.XiOrder s),
      actualJet hs hj y = actualJet hs hj y') : y = y' :=
  separates orbit_iff_jets y y' same

theorem actualJet_translate {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (u : ℝ) (y : Y Theta.K) :
    actualJet hs hj (U Theta.K u y) =
      Complex.exp (Complex.I*(u:ℂ)*s) *
        ∑ i ∈ Finset.range (j+1), (j.choose i:ℂ)*(Complex.I*(u:ℂ))^i *
          actualJet hs ((Nat.sub_le j i).trans_lt hj) y :=
  ell_translate orbit_iff_jets hs hj u y

theorem actualJet_G {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (y : domain Theta.K) :
    actualJet hs hj (G Theta.K y) =
      s*actualJet hs hj y.val + (j:ℂ)*actualJet hs ((Nat.sub_le j 1).trans_lt hj) y.val :=
  ell_G orbit_iff_jets hs hj y

theorem actual_vector_total :
    (Submodule.span ℂ {v : Y Theta.K | ∃ (s : ℂ) (hs : s ∈ Arithmetic.XiZeros) (j : ℕ)
      (hj : j < Arithmetic.XiOrder s),
        v = (InnerProductSpace.toDual ℂ (Y Theta.K)).symm (actualJet hs hj)}).topologicalClosure = ⊤ :=
  vector_total orbit_iff_jets

#check ell_q
#check ell_continuous
#check norm_ell_le
#check separates
#check ell_translate
#check ell_hasG
#check ell_G
#check vector_inner
#check vector_total
#check actualJet_q
#check actualJet_separates
#check actualJet_translate
#check actualJet_G
#check actual_vector_total
#print axioms ell_q
#print axioms ell_continuous
#print axioms norm_ell_le
#print axioms separates
#print axioms ell_translate
#print axioms ell_hasG
#print axioms ell_G
#print axioms vector_inner
#print axioms vector_total
#print axioms actualJet_q
#print axioms actualJet_separates
#print axioms actualJet_translate
#print axioms actualJet_G
#print axioms actual_vector_total

end HilbertPolya.Spectral.Translation.OperatorQuotJets
