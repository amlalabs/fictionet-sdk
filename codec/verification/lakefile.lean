import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../core/verification"
require fictionetSimd from "../../simd/verification"
-- The wire prelude (bytes, numbers in either byte order, the Internet
-- checksum), the RFC spec of codec's top theorems. coreProofs already
-- requires it, so no package that requires codec gains a dependency.
require wirePrelude from "prelude"

package codecProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

lean_lib FictionetCodec

lean_lib Library

@[default_target] lean_lib Proofs

@[default_target] lean_lib Driver

-- A translated source of `codec/src/machine.rs` meets an outlet of core's
-- `Machine.lean`.
@[default_target] lean_lib SourceRefines

-- What each codec parser and emitter reads and writes, in the wire
-- prelude's terms, proved over codec's translation.
@[default_target] lean_lib CodecMeaning where
  globs := #[.andSubmodules `CodecMeaning]

-- codec's top theorems: the translated building blocks against the RFC
-- specs. `Acceptance.lean` checks them.
@[default_target] lean_lib CodecRfc where
  globs := #[.submodules `CodecRfc]
