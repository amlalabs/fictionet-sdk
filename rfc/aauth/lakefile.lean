import Lake
open Lake DSL

-- AAuth/Wire.lean states the verification interface in the terms of the JOSE
-- and HTTP Message Signatures protocol specifications.
require rfcJose from "../jose"
require rfcHttpsig from "../httpsig"

package rfcAauth where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib AAuth where
  globs := #[.one `AAuth, .submodules `AAuth]
