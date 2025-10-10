import Lake
open Lake DSL

package "padic_functional_analysis" where
  version := v!"0.1.0"
  keywords := #["math"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`autoImplicit, false⟩
  ]

require "leanprover-community" / "mathlib"
require "reap" from git "https://github.com/frenzymath/reap.git" @ "main"

@[default_target]
lean_lib «PadicFunctionalAnalysis» where
  -- add any library configuration options here
