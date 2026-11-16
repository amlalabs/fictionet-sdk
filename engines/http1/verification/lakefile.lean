import Lake
open Lake DSL

require http1Spec from "../../../protocols/http1/verification/spec"

package httpEngineProofs where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http1EngineSpec
