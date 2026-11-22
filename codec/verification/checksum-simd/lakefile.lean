import Lake
open Lake DSL

-- The SIMD Internet checksum (`checksum::vector::internet_simd`) against
-- RFC 1071, over codec's translation and the SIMD spec. A package of its
-- own so that codec's proofs, and every package that requires them, do not
-- depend on the SIMD spec.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from ".."
require simdSpec from "../../../simd/verification/spec"
require wirePrelude from "../prelude"

package codecChecksumSimd where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib CodecChecksumSimd where
  roots := #[`CodecChecksumSimd, `CodecChecksumSimdExamples]
