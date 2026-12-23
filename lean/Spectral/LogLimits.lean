import Spectral.BoxData
import Spectral.LogBox

set_option autoImplicit false
namespace HilbertPolya.Spectral.PrimeBands.Refinement
open Filter Topology

theorem logBox_tends {n : ℕ} (hn : 0 < n) :
    GreedyCost.Box.Tends (logBox n) (Real.log n) := by
  have hw := logBox_width_tendsto hn
  have h₁ := tendsto_const_nhds (x := Real.log n) (f := (atTop : Filter ℕ))
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun d => Real.log n - (((logBox n d).hi : ℝ) - (logBox n d).lo))
        atTop (𝓝 (Real.log n)) by simpa using h₁.sub hw) h₁
    · intro d
      dsimp only
      linarith [(logBox_valid hn d).2]
    · exact fun d => (logBox_valid hn d).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁
      (show Tendsto (fun d => Real.log n + (((logBox n d).hi : ℝ) - (logBox n d).lo))
        atTop (𝓝 (Real.log n)) by simpa using h₁.add hw)
    · exact fun d => (logBox_valid hn d).2
    · intro d
      dsimp only
      linarith [(logBox_valid hn d).1]

#print axioms logBox_tends
end HilbertPolya.Spectral.PrimeBands.Refinement
