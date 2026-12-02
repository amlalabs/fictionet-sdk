import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"

package interfaceByteStream where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib interfaceByteStreamModules where
  roots := #[
    `FictionetInterfaceByteStream,
    `BuffersProofs,
    `PipeProofs,
    `PipeFailure,
    `PipeClosing,
    `PipeMemory,
    `PipeKept,
    `PipeStep,
    `PipeDrain]

-- The pipe and the queue of owned ranges it writes into, against `ByteStream`.

