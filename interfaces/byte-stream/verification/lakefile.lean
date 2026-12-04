import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require rfcByteStream from "../../../rfc/byte-stream"

package interfaceByteStream where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib interfaceByteStreamModules where
  roots := #[
    `BuffersProofs,
    `PipeProofs,
    `PipeFailure,
    `PipeClosing,
    `PipeMemory,
    `PipeKept,
    `PipeStep,
    `PipeDrain]

-- The pipe and the queue of owned ranges it writes into, against `ByteStream`.

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetInterfaceByteStream where
  srcDir := "generated"
