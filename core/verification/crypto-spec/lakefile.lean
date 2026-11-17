import Lake
open Lake DSL

-- The shared crypto specification: hashes, HMAC, HKDF, the TLS 1.3 and QUIC
-- key derivations, SSH key derivation, AEAD, X25519 and X448, signatures.
-- It imports no translation.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../../codec/verification/prelude"

package cryptoSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib CryptoSpec

@[default_target] lean_lib CryptoSpecExamples where
  roots := #[`CryptoSpec.Examples]

@[default_target] lean_lib CryptoSpecSignatureExamples where
  roots := #[`CryptoSpec.SignatureExamples]

@[default_target] lean_lib CryptoSpecMlKemExamples where
  roots := #[`CryptoSpec.MlKemExamples]
