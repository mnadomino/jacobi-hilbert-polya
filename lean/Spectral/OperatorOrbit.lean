import Spectral.OperatorApproach
import Spectral.OperatorExclude
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Translation
open OperatorEdge Real

/-- The closed orbit is exactly the common kernel of the Fourier jets
through the full analytic multiplicities of the distinct Xi parameters. -/
theorem orbit_iff_jets :
    ∀ g : X, g ∈ I Theta.K ↔ ∀ z ∈ Arithmetic.XiZeros, ∀ j < Arithmetic.XiOrder z,
      iteratedDeriv j (fourier g) z = 0 :=
  jets_of_approach Radial.approach

#check orbit_iff_jets
#print axioms orbit_iff_jets

end HilbertPolya.Spectral.Translation
