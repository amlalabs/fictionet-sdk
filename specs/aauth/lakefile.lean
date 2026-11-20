import Lake
open Lake DSL

-- AAuth/Wire.lean states the verification interface in the terms of the JOSE
-- and HTTP Message Signatures protocol specifications.
require joseRfcSpec from "../../rfc/jose"
require protoHttpsigSpec from "../../rfc/httpsig"

package aauth where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib AAuth where
  globs := #[.one `AAuth, .submodules `AAuth]
