import Lake
open Lake DSL

-- SignatureBase/Crypto.lean states the registered algorithms of RFC 9421 3.3
-- with the crypto specification's functions.
require rfcCrypto from "../crypto"

package rfcHttpsig where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib StructuredFields where
  globs := #[.andSubmodules `StructuredFields]
@[default_target] lean_lib SignatureBase where
  globs := #[.andSubmodules `SignatureBase]
