import Lake
open Lake DSL

require coreProofs from "../../core/verification"
require fictionetSimd from "../../simd/verification"
-- The wire prelude (bytes, numbers in either byte order, the Internet
-- checksum), the RFC spec of codec's top theorems. coreProofs already
-- requires it, so no package that requires codec gains a dependency.
require wirePrelude from "prelude"

package codecProofs
lean_lib FictionetCodec

lean_lib Library

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib codecProofsModules where
  roots := #[
    `Proofs,
    `Driver,
    `SourceRefines]

-- A translated source of `codec/src/machine.rs` meets an outlet of core's
-- `Machine.lean`.

-- What each codec parser and emitter reads and writes, in the wire
-- prelude's terms, proved over codec's translation.
@[default_target] lean_lib CodecMeaning where
  globs := #[.andSubmodules `CodecMeaning]

-- codec's top theorems: the translated building blocks against the RFC
-- specs. `Acceptance.lean` checks them.
@[default_target] lean_lib CodecRfc where
  globs := #[.submodules `CodecRfc]
