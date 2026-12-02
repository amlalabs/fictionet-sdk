import Lake
open Lake DSL

require cryptoSpec from "../../core/verification/crypto-spec"
require jsonProtoSpec from "../json"

package joseRfcSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib JoseSpec where
  globs := #[.andSubmodules `Jose.Spec]

@[default_target] lean_lib JoseFacts where
  globs := #[.andSubmodules `Jose.Facts]

@[default_target] lean_lib JoseWitnesses where
  globs := #[.andSubmodules `Jose.Witnesses]
