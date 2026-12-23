import Lake
open Lake DSL

package HilbertPolyaPilot

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI where
  globs := #[.submodules `OAI]
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib OpenAIComparisonConcrete where
  roots := #[`OpenAIComparisonNoExcess, `OpenAIComparisonIdentification, `OpenAIComparisonConcrete]

lean_lib Spectral where
  globs := #[.submodules `Spectral]
