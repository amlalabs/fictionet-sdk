import Lake
open Lake DSL

require core from "../../../core/verification"
require rfcCrypto from "../../../../rfc/crypto"

-- The translated `base/crypto/kdf/src` against `CryptoSpec`.
package kdf
-- The Aeneas translation (`cargo xtask aeneas kdf`).
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib kdfModules where
  roots := #[
    `Crypto,
    `CryptoTls13,
    `CryptoObligations,
    `CryptoVectors,
    `CryptoSha1]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetKdf where
  srcDir := "generated"
