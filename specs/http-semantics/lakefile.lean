import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"

package httpSemanticsSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib HttpSemantics

/-- The witness that every obligation of the contract holds at once. -/
@[default_target] lean_lib HttpSemanticsSatisfiable where
  roots := #[`HttpSemantics.Satisfiable]
