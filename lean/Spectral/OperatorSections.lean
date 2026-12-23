import Spectral.OperatorMinMax
import Spectral.OperatorNuclear

/-! Trace convergence of the finite arithmetic sections via approximation numbers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology InnerProductSpace

namespace HilbertPolya.Spectral.Translation.OperatorSections
open OperatorApproximation OperatorMinMax OperatorNuclear OperatorSection

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem trace_class {u v : ℕ → V} {T : V →L[ℂ] V}
    (hu : Summable (fun n => ‖u n‖ * ‖v n‖))
    (ht : HasSum (fun n => rankOne ℂ (u n) (v n)) T) :
    Summable (singular T) := by
  refine summable_singular T (B := ∑' n, ‖u n‖ * ‖v n‖) (tsum_nonneg fun n => by positivity) ?_
  intro m f g hf hg
  exact full hf hg hu ht

theorem vanishing {Z : ℕ → V →L[ℂ] V} {b : ℕ → ℝ} (h : Tendsto b atTop (𝓝 0))
    (hc : ∀ n, 0 ≤ b n ∧ OrthonormalBound (Z n) (b n)) :
    (∀ n, Summable (singular (Z n))) ∧ Tendsto (fun n => traceSum (Z n)) atTop (𝓝 0) := by
  refine ⟨fun n => summable_singular _ (hc n).1 (hc n).2, ?_⟩
  refine squeeze_zero (fun n => tsum_nonneg (singular_nonneg (Z n)))
    (fun n => traceSum_le _ (hc n).1 (hc n).2) ?_
  simpa only [mul_zero] using h.const_mul 2
end

theorem arithmetic_trace : Summable (singular (E := E) (F := E) B) := by
  obtain ⟨u,v,hu,ht⟩ := nuclear
  exact trace_class (V := E) hu ht

variable (S : ℕ → Submodule ℂ E) [∀ n, FiniteDimensional ℂ (S n)]

def sectionOp (n : ℕ) : E →L[ℂ] E := (S n).starProjection ∘L B ∘L (S n).starProjection

theorem convergence (hl : ∀ a, Tendsto (fun n => (S n).starProjection a) atTop (𝓝 a)) :
    (∀ n, Summable (singular (E := E) (F := E) (sectionOp S n - B))) ∧
      Tendsto (fun n => traceSum (E := E) (F := E) (sectionOp S n - B)) atTop (𝓝 0) := by
  obtain ⟨b,h,hc⟩ := arithmetic S hl
  exact vanishing (V := E) (Z := fun n => sectionOp S n - B) h hc

theorem uniform_bound (hl : ∀ a, Tendsto (fun n => (S n).starProjection a) atTop (𝓝 a)) :
    (∀ n, Summable (singular (E := E) (F := E) (sectionOp S n))) ∧
    ∃ C : ℝ, ∀ n, traceSum (E := E) (F := E) (sectionOp S n) ≤ C := by
  obtain ⟨hs,ht⟩ := convergence S hl
  exact input_trace_bound (E := E) (F := E) (sectionOp S) B arithmetic_trace hs ht

#check trace_class
#print axioms trace_class
#check vanishing
#print axioms vanishing
#check arithmetic_trace
#print axioms arithmetic_trace
#check convergence
#print axioms convergence
#check uniform_bound
#print axioms uniform_bound
end HilbertPolya.Spectral.Translation.OperatorSections
