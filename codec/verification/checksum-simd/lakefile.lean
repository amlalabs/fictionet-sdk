import Lake
open Lake DSL

-- The SIMD Internet checksum (`checksum::vector::internet_simd`) against
-- RFC 1071, over codec's translation and the SIMD spec. A package of its
-- own so that codec's proofs, and every package that requires them, do not
-- depend on the SIMD spec.
require coreProofs from "../../../core/verification"
require codecProofs from ".."
require simdSpec from "../../../simd/verification/spec"
require wirePrelude from "../prelude"

package codecChecksumSimd where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib CodecChecksumSimd where
  roots := #[`CodecChecksumSimd, `CodecChecksumSimdExamples]
