import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require cryptoSpec from "../../../core/verification/crypto-spec"

-- The translated `crypto/kdf/src` against `CryptoSpec`.
package kdfProofs
-- The Aeneas translation (`cargo xtask aeneas kdf`).
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib kdfProofsModules where
  roots := #[
    `FictionetKdf,
    `Crypto,
    `CryptoTls13,
    `CryptoObligations,
    `CryptoVectors,
    `CryptoSha1]

