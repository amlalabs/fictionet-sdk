import Lake
open Lake DSL

require cryptoSpec from "../../core/verification/crypto-spec"
require jsonProtoSpec from "../json"

package joseRfcSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib JoseSpec where
  globs := #[.andSubmodules `Jose.Spec]

@[default_target] lean_lib JoseFacts where
  globs := #[.andSubmodules `Jose.Facts]

@[default_target] lean_lib JoseWitnesses where
  globs := #[.andSubmodules `Jose.Witnesses]
