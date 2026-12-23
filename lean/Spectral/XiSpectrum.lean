import Spectral.ThetaMellin
import Spectral.XiEndpoint
import Spectral.XiGrowth
import Spectral.XiJensen
import Spectral.XiStrip
import Spectral.TwoPrime

/-! Supply the analytic data of the actual entire Xi function before detection. -/
set_option autoImplicit false
noncomputable section
namespace HilbertPolya.Spectral.Arithmetic

theorem Xi_count : RadialOrderBound XiZeros XiOrder :=
  radial_of_growth (growth_of_bounds theta_bound even_bound)

theorem Xi_off : ∀ z ∈ XiZeros, z.re ≠ 0 :=
  Xi_off_of_bounds theta_bound even_bound

theorem Xi_data : SpectrumData XiZeros XiOrder :=
  ⟨Xi_strip, XiZeros_bounded Xi_strip, Xi_off, XiZeros_orders, XiZeros_neg,
    XiZeros_conjugate, Xi_count⟩

#check Xi_data
#print axioms Xi_count
#print axioms Xi_off
#print axioms Xi_data
end HilbertPolya.Spectral.Arithmetic
