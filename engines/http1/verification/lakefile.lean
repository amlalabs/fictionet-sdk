import Lake
open Lake DSL

require http1Spec from "../../../protocols/http1/verification/spec"

package httpEngineProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http1EngineSpec

@[default_target] lean_lib Http1CapacityExamples

@[default_target] lean_lib Http1Satisfiable
