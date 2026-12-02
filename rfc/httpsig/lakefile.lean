import Lake
open Lake DSL

-- SignatureBase/Crypto.lean states the registered algorithms of RFC 9421 3.3
-- with the crypto specification's functions.
require cryptoSpec from "../../core/verification/crypto-spec"

package protoHttpsigSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib StructuredFields where
  globs := #[.andSubmodules `StructuredFields]
@[default_target] lean_lib SignatureBase where
  globs := #[.andSubmodules `SignatureBase]
