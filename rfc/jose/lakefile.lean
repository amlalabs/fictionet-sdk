import Lake
open Lake DSL

require rfcCrypto from "../crypto"
require rfcJson from "../json"

package rfcJose where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib JoseSpec where
  globs := #[.andSubmodules `Jose.Spec]

@[default_target] lean_lib JoseFacts where
  globs := #[.andSubmodules `Jose.Facts]

@[default_target] lean_lib JoseWitnesses where
  globs := #[.andSubmodules `Jose.Witnesses]
