import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require cryptoSpec from "../../../core/verification/crypto-spec"

-- The translated `crypto/kdf/src` against `CryptoSpec`.
package kdfProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- The Aeneas translation (`cargo xtask aeneas kdf`).
@[default_target] lean_lib FictionetKdf

@[default_target] lean_lib Crypto

@[default_target] lean_lib CryptoTls13

@[default_target] lean_lib CryptoObligations

@[default_target] lean_lib CryptoVectors

@[default_target] lean_lib CryptoSha1
