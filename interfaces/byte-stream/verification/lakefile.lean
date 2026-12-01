import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"

package interfaceByteStream where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceByteStream

-- The pipe and the queue of owned ranges it writes into, against `ByteStream`.
@[default_target] lean_lib BuffersProofs

@[default_target] lean_lib PipeProofs

@[default_target] lean_lib PipeFailure

@[default_target] lean_lib PipeClosing

@[default_target] lean_lib PipeMemory

@[default_target] lean_lib PipeKept

@[default_target] lean_lib PipeStep

@[default_target] lean_lib PipeDrain
