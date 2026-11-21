import Lake
open Lake DSL

require cryptoSpec from "../../core/verification/crypto-spec"
require jsonProtoSpec from "../json"

package joseRfcSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib JoseProtoSpec
@[default_target] lean_lib JoseBase64
@[default_target] lean_lib JoseExamples
@[default_target] lean_lib JoseRfc
@[default_target] lean_lib JoseSatisfiable
