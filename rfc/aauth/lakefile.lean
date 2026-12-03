import Lake
open Lake DSL

-- AAuth/Wire.lean states the verification interface in the terms of the JOSE
-- and HTTP Message Signatures protocol specifications.
require joseRfcSpec from "../../rfc/jose"
require protoHttpsigSpec from "../../rfc/httpsig"

package aauth where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib AAuth where
  globs := #[.one `AAuth, .submodules `AAuth]
