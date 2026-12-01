import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require cryptoSpec from "../../../core/verification/crypto-spec"

-- The translated `crypto/kdf/src` against `CryptoSpec`.
package kdfProofs
-- The Aeneas translation (`cargo xtask aeneas kdf`).
@[default_target] lean_lib FictionetKdf

@[default_target] lean_lib Crypto

@[default_target] lean_lib CryptoTls13

@[default_target] lean_lib CryptoObligations

@[default_target] lean_lib CryptoVectors

@[default_target] lean_lib CryptoSha1
