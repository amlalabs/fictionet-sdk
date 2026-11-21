import Lake
open Lake DSL

-- SignatureBase/Crypto.lean states the registered algorithms of RFC 9421 3.3
-- with the crypto specification's functions.
require cryptoSpec from "../../core/verification/crypto-spec"

package protoHttpsigSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib StructuredFields where
  globs := #[.andSubmodules `StructuredFields]
@[default_target] lean_lib SignatureBase where
  globs := #[.andSubmodules `SignatureBase]
