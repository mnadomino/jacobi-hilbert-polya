-- Adapted from the Sonnet draft in presentation/haiku-lean/sonnet/FT/F02_4.lean.
import Spectral.BandMultiplicity
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! F02.3 and F02.4. Reindex the signed occurrences using
`SpectrumData.signedLabels` and compute the diagonal basis sum for a supplied
functional calculus. The arithmetic expression is written explicitly as `Wf`.
The proof of the identity uses the following manuscript inputs:
* `hdiag`: spectral theorem for D (fhat f)(D) diagonal in the eigenbasis with signed eigenvalues
  (manuscript: "The spectral theorem makes fhat(D) trace class").
* `hsum`: T05.3 conclusion (absolute convergence of the spectral sum).
* `hweil`: Proposition prop:weil / T05.8 conclusion: sum_s m_s fhat(s) = W(f). -/

set_option autoImplicit false
noncomputable section
open scoped Real ComplexConjugate InnerProductSpace ContDiff
open MeasureTheory
open scoped Convolution

namespace HilbertPolya.Sonnet.F02

open HilbertPolya.Spectral

/-- fhat(s) = integral f(x) e^{x (i s)} dx (manuscript sign convention, as in T05). -/
def fhat (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp ((x : ℂ) * (Complex.I * s))

/-- Real multiplier Re psi(1/4 + i t/2) - log pi, written as in T05_8 (`Rt`). -/
def Rt (t : ℝ) : ℝ :=
  (Complex.digamma (((1 / 2 : ℂ) + Complex.I * (t : ℂ)) / 2)).re - Real.log π

/-- The prime term sum_{n>=2} Lambda(n)/sqrt n (f(log n)+f(-log n)) (n = 0,1 contribute 0). -/
def primeTerm (f : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.sqrt n : ℂ)) *
    (f (Real.log n) + f (-Real.log n))

/-- W(f) of trace.tex eq:weil. -/
def Wf (f : ℝ → ℂ) : ℂ :=
  fhat f (Complex.I / 2) + fhat f (-Complex.I / 2) +
    (1 / (2 * (π : ℂ))) * (∫ t : ℝ, ((Rt t : ℝ) : ℂ) * fhat f t) - primeTerm f

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Z : Set ℂ} {m : ℂ → ℕ}

/-- Trace in an orthonormal basis. -/
def basisTrace {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℂ :=
  ∑' i, ⟪b i, T (b i)⟫_ℂ

/-- Signed eigenvalue attached to an occurrence. -/
abbrev sigLabel (x : PairLabel Z m × Bool) : ℂ := signedOccurrence (@repPair Z m) x

theorem sigLabel_mem (h : SpectrumData Z m) (x : PairLabel Z m × Bool) :
    sigLabel x ∈ Z := by
  have hx : repPair x.1 ∈ Z := x.1.1.property.1
  unfold sigLabel signedOccurrence
  split_ifs
  · exact (h.neg _ hx).1
  · exact hx

/-- The occurrence map into the zero set. -/
def occ (h : SpectrumData Z m) (x : PairLabel Z m × Bool) : Z := ⟨sigLabel x, sigLabel_mem h x⟩

/-- Fiber of `occ` over `z` has `m z` elements. -/
def fiberEquiv (h : SpectrumData Z m) (z : Z) :
    {x : PairLabel Z m × Bool // occ h x = z} ≃ Fin (m z.1) :=
  (Equiv.subtypeEquivRight (fun x => by
      constructor
      · intro hx; exact congrArg Subtype.val hx
      · intro hx; exact Subtype.ext hx)).trans (h.signedLabels z.1 z.2)

/-- Sum over the signed occurrences equals the spectral sum with multiplicities. -/
theorem occ_tsum (h : SpectrumData Z m) (g : ℂ → ℂ)
    (hsum : Summable (fun s : Z => (m s.1 : ℝ) * ‖g s.1‖)) :
    ∑' x : PairLabel Z m × Bool, g (sigLabel x) = ∑' s : Z, (m s.1 : ℂ) * g s.1 := by
  classical
  let φ := occ h
  have hfin : ∀ z : Z, Nat.card {x : PairLabel Z m × Bool // φ x = z} = m z.1 := fun z => by
    rw [Nat.card_congr (fiberEquiv h z), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfinite : ∀ z : Z, Finite {x : PairLabel Z m × Bool // φ x = z} := fun z =>
    Finite.of_equiv _ (fiberEquiv h z).symm
  let e := Equiv.sigmaFiberEquiv φ
  have hs1 : ∀ z : Z, Summable (fun c : {x : PairLabel Z m × Bool // φ x = z} => ‖g z.1‖) :=
    fun z => by
      have := hfinite z
      have := Fintype.ofFinite {x : PairLabel Z m × Bool // φ x = z}
      exact (hasSum_fintype _).summable
  have hnorm : ∀ z : Z, ∑' c : {x : PairLabel Z m × Bool // φ x = z}, ‖g z.1‖ =
      (m z.1 : ℝ) * ‖g z.1‖ := fun z => by
    rw [tsum_const, hfin z, nsmul_eq_mul]
  have hS : Summable (fun p : (Σ z : Z, {x : PairLabel Z m × Bool // φ x = z}) => ‖g p.1.1‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨hs1, by simpa [hnorm] using hsum⟩
  have hSc : Summable (fun p : (Σ z : Z, {x : PairLabel Z m × Bool // φ x = z}) => g p.1.1) :=
    Summable.of_norm hS
  have hcomp : (fun x : PairLabel Z m × Bool => g (sigLabel x)) ∘ e =
      fun p : (Σ z : Z, {x : PairLabel Z m × Bool // φ x = z}) => g p.1.1 := by
    funext p
    obtain ⟨z, x, hx⟩ := p
    simp only [Function.comp, e, Equiv.sigmaFiberEquiv_apply]
    rw [← hx]
    rfl
  have hs2 : ∀ z : Z, Summable (fun c : {x : PairLabel Z m × Bool // φ x = z} => g z.1) :=
    fun z => by
      have := hfinite z
      have := Fintype.ofFinite {x : PairLabel Z m × Bool // φ x = z}
      exact (hasSum_fintype _).summable
  rw [← e.tsum_eq]
  have h2 : ∑' c, g (sigLabel (e c)) = ∑' p : (Σ z : Z, {x : PairLabel Z m × Bool // φ x = z}), g p.1.1 :=
    tsum_congr (congrFun hcomp)
  rw [h2, hSc.tsum_sigma' hs2]
  refine tsum_congr (fun z => ?_)
  show ∑' c : {x : PairLabel Z m × Bool // φ x = z}, g z.1 = _
  rw [tsum_const, hfin z, nsmul_eq_mul]

/-- F02.3. Under the spectral theorem input `hdiag`, the T05.3 summability `hsum` and the
T05.8 identity `hweil`, the basis trace of fhat(D) is the spectral sum and equals W(f). -/
theorem trace_identity (h : SpectrumData Z m)
    (b : HilbertBasis (PairLabel Z m × Bool) ℂ H)
    (Φ : (ℝ → ℂ) → (H →L[ℂ] H))
    (hdiag : ∀ (f : ℝ → ℂ) (x : PairLabel Z m × Bool), Φ f (b x) = fhat f (sigLabel x) • b x)
    (f : ℝ → ℂ)
    (hsum : Summable (fun s : Z => (m s.1 : ℝ) * ‖fhat f s.1‖))
    (hweil : ∑' s : Z, (m s.1 : ℂ) * fhat f s.1 = Wf f) :
    basisTrace b (Φ f) = ∑' s : Z, (m s.1 : ℂ) * fhat f s.1 ∧ basisTrace b (Φ f) = Wf f := by
  have hdiagval : ∀ x : PairLabel Z m × Bool, ⟪b x, Φ f (b x)⟫_ℂ = fhat f (sigLabel x) := by
    intro x
    rw [hdiag f x, inner_smul_right]
    have h1 : ⟪b x, b x⟫_ℂ = 1 := by
      have := (orthonormal_iff_ite.mp b.orthonormal) x x
      simpa using this
    rw [h1, mul_one]
  have hTr : basisTrace b (Φ f) = ∑' x : PairLabel Z m × Bool, fhat f (sigLabel x) :=
    tsum_congr hdiagval
  have h1 : basisTrace b (Φ f) = ∑' s : Z, (m s.1 : ℂ) * fhat f s.1 := by
    rw [hTr]; exact occ_tsum h (fhat f) hsum
  exact ⟨h1, h1.trans hweil⟩
/-- f^*(x) = conj f(-x). -/
def fstar (f : ℝ → ℂ) (x : ℝ) : ℂ := conj (f (-x))

/-- Convolution square f^* * f. -/
def conv (f : ℝ → ℂ) : ℝ → ℂ :=
  (fstar f) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f

theorem fstar_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fstar f) :=
  Complex.conjCLE.contDiff.comp (hf.comp contDiff_neg)

theorem fstar_compact {f : ℝ → ℂ} (hc : HasCompactSupport f) : HasCompactSupport (fstar f) :=
  (hc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := conj) (by simp)

theorem conv_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (conv f) :=
  HasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hc
    ((fstar_contDiff hf).continuous.locallyIntegrable) hf

theorem conv_compact {f : ℝ → ℂ} (hc : HasCompactSupport f) : HasCompactSupport (conv f) :=
  (fstar_compact hc).convolution (ContinuousLinearMap.mul ℝ ℂ) hc

/-- Fourier transform of the convolution square (trace.tex: the conjugated argument). -/
theorem fhat_conv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (s : ℂ) :
    fhat (conv f) s = conj (fhat f (conj s)) * fhat f s := by
  have hcont : Continuous f := hf.continuous
  have hg : Continuous (fstar f) := (fstar_contDiff hf).continuous
  have hgc := fstar_compact hc
  set g' : ℝ → ℂ := fun y => fstar f y * Complex.exp ((y : ℂ) * (Complex.I * s)) with hg'
  set f' : ℝ → ℂ := fun y => f y * Complex.exp ((y : ℂ) * (Complex.I * s)) with hf'
  have hgi : Integrable g' := (hg.mul (by fun_prop)).integrable_of_hasCompactSupport hgc.mul_right
  have hfi : Integrable f' := (hcont.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right
  have key := integral_convolution (L := ContinuousLinearMap.mul ℝ ℂ) (μ := volume) (ν := volume)
    hgi hfi
  have hpt : ∀ x : ℝ, (g' ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f') x =
      conv f x * Complex.exp ((x : ℂ) * (Complex.I * s)) := by
    intro x
    simp only [convolution_def, conv, ContinuousLinearMap.mul_apply', hg', hf']
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have : Complex.exp ((x : ℂ) * (Complex.I * s)) =
        Complex.exp ((y : ℂ) * (Complex.I * s)) * Complex.exp (((x - y : ℝ) : ℂ) * (Complex.I * s)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hL : fhat (conv f) s = ∫ x : ℝ, (g' ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f') x := by
    unfold fhat
    exact integral_congr_ae (ae_of_all _ fun x => (hpt x).symm)
  have hgint : ∫ y : ℝ, g' y = conj (fhat f (conj s)) := by
    unfold fhat
    rw [← integral_conj]
    rw [← integral_neg_eq_self (fun y : ℝ => g' y) volume]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hg', fstar, neg_neg, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
    congr 2
    push_cast; ring
  rw [hL, key, ContinuousLinearMap.mul_apply', hgint]
  rfl
/-- F02.4. W(f^* * f) = Tr(fhat(D)^* fhat(D)) >= 0 for compact smooth complex f, with the
real signed spectrum `hreal` (the band hypothesis conclusion, Theorem detection). -/
theorem convolution_square_nonneg [CompleteSpace H] (h : SpectrumData Z m)
    (hreal : ∀ s ∈ Z, s.im = 0)
    (b : HilbertBasis (PairLabel Z m × Bool) ℂ H)
    (Φ : (ℝ → ℂ) → (H →L[ℂ] H))
    (hdiag : ∀ (f : ℝ → ℂ) (x : PairLabel Z m × Bool), Φ f (b x) = fhat f (sigLabel x) • b x)
    -- T05.3 for every compact smooth test
    (hsumAll : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      Summable (fun s : Z => (m s.1 : ℝ) * ‖fhat g s.1‖))
    -- T05.8 / Proposition prop:weil for every compact smooth test
    (hweilAll : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∑' s : Z, (m s.1 : ℂ) * fhat g s.1 = Wf g)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Wf (conv f) = basisTrace b ((ContinuousLinearMap.adjoint (Φ f)).comp (Φ f)) ∧
      ∃ r : ℝ, 0 ≤ r ∧ Wf (conv f) = (r : ℂ) := by
  have hid := (trace_identity h b Φ hdiag (conv f)
    (hsumAll _ (conv_contDiff hf hc) (conv_compact hc))
    (hweilAll _ (conv_contDiff hf hc) (conv_compact hc))).2
  have hone : ∀ x : PairLabel Z m × Bool, ⟪b x, b x⟫_ℂ = 1 := fun x => by
    have := (orthonormal_iff_ite.mp b.orthonormal) x x
    simpa using this
  have hn : ∀ x : PairLabel Z m × Bool, ‖Φ f (b x)‖ = ‖fhat f (sigLabel x)‖ := fun x => by
    rw [hdiag f x, norm_smul, b.orthonormal.1 x, mul_one]
  have hpt : ∀ x : PairLabel Z m × Bool,
      ⟪b x, ((ContinuousLinearMap.adjoint (Φ f)).comp (Φ f)) (b x)⟫_ℂ =
        (((‖fhat f (sigLabel x)‖ ^ 2 : ℝ)) : ℂ) := by
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, hn x]
    simp [Complex.ofReal_pow]
  have hW : Wf (conv f) = basisTrace b ((ContinuousLinearMap.adjoint (Φ f)).comp (Φ f)) := by
    rw [← hid]
    unfold basisTrace
    refine tsum_congr (fun x => ?_)
    rw [hpt x, hdiag (conv f) x, inner_smul_right, hone x, mul_one, fhat_conv hf hc]
    have hr : conj (sigLabel x) = sigLabel x := by
      rw [Complex.conj_eq_iff_im]
      exact hreal _ (sigLabel_mem h x)
    rw [hr, Complex.conj_mul']
    simp [Complex.ofReal_pow]
  refine ⟨hW, ∑' i, ‖Φ f (b i)‖ ^ 2, tsum_nonneg (fun i => by positivity), ?_⟩
  rw [hW]
  unfold basisTrace
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun x => ?_)
  rw [hpt x, hn x]

#print axioms convolution_square_nonneg
#print axioms fhat_conv
#print axioms occ_tsum
#print axioms trace_identity
end HilbertPolya.Sonnet.F02
