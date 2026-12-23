import Spectral.OperatorRieszRoots
import Spectral.OperatorRootSupport

set_option autoImplicit false
open Filter Module End
open scoped Topology

namespace HilbertPolya.Spectral.OperatorLimitSupport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem support {T B : H →L[ℂ] H} (hc : IsCompactOperator T)
    (hB : Tendsto (fun n : ℕ => PowerRoot.Ck (n+1) T) atTop (𝓝 B)) :
    B.kerᗮ =
      (⨆ z : {z : ℂ // z ≠ 0}, genEigenspace (star T).toLinearMap z.val ⊤).topologicalClosure := by
  apply OperatorRootSupport.support_of_ranges hc hB
  intro r hr hres
  rw [OperatorGramCut.adjoint_range _ (Contours.idempotent hr hres)]
  exact OperatorRieszRoots.range_eq_roots hc hr hres

#print axioms support
end HilbertPolya.Spectral.OperatorLimitSupport