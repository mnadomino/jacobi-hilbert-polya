import Spectral.OperatorQuotJets
import Spectral.OperatorLaplace
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The adjoint chain of the actual quotient Fourier jets. -/
set_option autoImplicit false
noncomputable section

namespace HilbertPolya.Spectral.Translation.OperatorAdjoint
open OperatorQuotJets
open scoped ComplexConjugate InnerProductSpace BigOperators

/-- The existing generator, with its existing domain. -/
def generator (K : X) : Y K →ₗ.[ℂ] Y K := ⟨domain K,G K⟩

theorem generator_dense (K : X) : Dense ((generator K).domain : Set (Y K)) :=
  dense_domain K

abbrev k {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) : Y Theta.K :=
  vector orbit_iff_jets hs hj

theorem k_inner {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (y : Y Theta.K) :
    ⟪k hs hj,y⟫_ℂ = actualJet hs hj y :=
  vector_inner orbit_iff_jets hs hj y

private theorem adjoint_pair {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) (y : (generator Theta.K).domain) :
    ⟪conj s • k hs hj + (j:ℂ) • k hs ((Nat.sub_le j 1).trans_lt hj), y.val⟫_ℂ =
      ⟪k hs hj, generator Theta.K y⟫_ℂ := by
  rw [inner_add_left,inner_smul_left (𝕜 := ℂ) (k hs hj) y.val (conj s),
    inner_smul_left (𝕜 := ℂ) (k hs ((Nat.sub_le j 1).trans_lt hj)) y.val (j:ℂ),
    k_inner,k_inner,k_inner]
  simp only [Complex.conj_conj,Complex.conj_natCast]
  exact (actualJet_G hs hj y).symm

theorem k_mem_adjoint_domain {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) :
    k hs hj ∈ (generator Theta.K).adjoint.domain :=
  LinearPMap.mem_adjoint_domain_of_exists _ ⟨_,adjoint_pair hs hj⟩

/-- The spectral parameter is conjugated and the integer lowering
coefficient is real. At order zero the lowering term vanishes. -/
theorem adjoint_k {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) :
    (generator Theta.K).adjoint ⟨k hs hj,k_mem_adjoint_domain hs hj⟩ =
      conj s • k hs hj + (j:ℂ) • k hs ((Nat.sub_le j 1).trans_lt hj) :=
  LinearPMap.adjoint_apply_eq (generator_dense _) _ (adjoint_pair hs hj)

theorem adjoint_chain {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    {j : ℕ} (hj : j < Arithmetic.XiOrder s) :
    (generator Theta.K).adjoint ⟨k hs hj,k_mem_adjoint_domain hs hj⟩ - conj s • k hs hj =
      (j:ℂ) • k hs ((Nat.sub_le j 1).trans_lt hj) := by
  rw [adjoint_k]
  abel

theorem k_zero_ne_zero {s : ℂ} (hs : s ∈ Arithmetic.XiZeros)
    (hj : 0 < Arithmetic.XiOrder s) : k hs hj ≠ 0 := by
  have hstrip := (Arithmetic.Xi_strip s hs).trans_lt (by norm_num : (1/2:ℝ) < 1)
  let a : DiskSeq := lp.single 2 (0:ℕ) (1:ℂ)
  let g : X := diskUnitary.symm a
  have he (w : ℂ) : diskEval a w = 1 := by
    unfold diskEval
    rw [tsum_eq_single 0]
    · simp [a]
    · intro n hn
      simp [a,Pi.single_eq_of_ne hn]
  have htest : actualJet hs hj (q Theta.K g) = stripP s := by
    rw [actualJet_q,iteratedDeriv_zero]
    change fourier (diskUnitary.symm a) s = _
    rw [fourier_diskUnitary_symm _ _ hstrip,he,mul_one]
  intro hk
  rw [← k_inner hs hj,hk,inner_zero_left] at htest
  exact stripP_ne_zero s hstrip htest.symm

/-- A chain with nonzero initial vector and lowering coefficients 1,2,...
is independent. The lowering map only needs to be defined on a submodule
containing the displayed chain. -/
private theorem lowering_independent {E : Type*} [AddCommGroup E] [Module ℂ E]
    {S : Submodule ℂ E} (T : S →ₗ[ℂ] E) (n : ℕ) :
    ∀ (v : Fin n → S),
      (∀ i : Fin n, i.val = 0 → (v i : E) ≠ 0) →
      (∀ i : Fin n, T (v i) =
        (i.val:ℂ) • (v ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩ : E)) →
      LinearIndependent ℂ (fun i => (v i : E)) := by
  induction n with
  | zero =>
    intro v _ _
    exact Fintype.linearIndependent_iff.mpr fun _ _ i => i.elim0
  | succ n ih =>
    intro v hbase hstep
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hsub : (∑ i, c i • v i) = 0 :=
      S.subtype_injective (by simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply] using hc)
    have he := congrArg T hsub
    simp only [map_sum,map_smul,map_zero,hstep] at he
    rw [Fin.sum_univ_succ] at he
    simp only [Fin.val_zero,Nat.cast_zero,zero_smul,smul_zero,zero_add,
      Fin.val_succ,Nat.succ_sub_one,← mul_smul] at he
    let w (i : Fin n) := v i.castSucc
    have hw : LinearIndependent ℂ (fun i => (w i : E)) := by
      apply ih w
      · exact fun i hi => hbase i.castSucc hi
      · intro i
        exact hstep i.castSucc
    have hc_tail (i : Fin n) : c i.succ = 0 := by
      have hzero : c i.succ * (↑(i.val+1:ℕ):ℂ) = 0 :=
        (Fintype.linearIndependent_iff.mp hw)
          (fun t => c t.succ * (↑(t.val+1:ℕ):ℂ)) he i
      exact (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast (Nat.succ_ne_zero i.val))
    have hc0 : c 0 = 0 := by
      rw [Fin.sum_univ_succ] at hc
      simp only [hc_tail,zero_smul,Finset.sum_const_zero,add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hbase 0 rfl)
    intro i
    exact Fin.cases hc0 hc_tail i

/-- The entire jet chain at a fixed zero is linearly independent. -/
theorem k_linearIndependent {s : ℂ} (hs : s ∈ Arithmetic.XiZeros) :
    LinearIndependent ℂ (fun j : Fin (Arithmetic.XiOrder s) => k hs j.isLt) := by
  let B := (generator Theta.K).adjoint
  let T : B.domain →ₗ[ℂ] Y Theta.K := B.toFun - conj s • B.domain.subtype
  let v (j : Fin (Arithmetic.XiOrder s)) : B.domain :=
    ⟨k hs j.isLt,k_mem_adjoint_domain hs j.isLt⟩
  apply lowering_independent T (Arithmetic.XiOrder s) v
  · intro j hj
    change k hs j.isLt ≠ 0
    obtain ⟨j,hjlt⟩ := j
    change j = 0 at hj
    subst j
    exact k_zero_ne_zero hs hjlt
  · intro j
    exact adjoint_chain hs j.isLt

theorem k_total :
    (Submodule.span ℂ {v : Y Theta.K | ∃ (s : ℂ) (hs : s ∈ Arithmetic.XiZeros)
      (j : ℕ) (hj : j < Arithmetic.XiOrder s), v = k hs hj}).topologicalClosure = ⊤ :=
  actual_vector_total

#check k_mem_adjoint_domain
#check adjoint_k
#check adjoint_chain
#check k_zero_ne_zero
#check k_linearIndependent
#check k_total
#print axioms k_mem_adjoint_domain
#print axioms adjoint_k
#print axioms adjoint_chain
#print axioms k_zero_ne_zero
#print axioms k_linearIndependent
#print axioms k_total

end HilbertPolya.Spectral.Translation.OperatorAdjoint
