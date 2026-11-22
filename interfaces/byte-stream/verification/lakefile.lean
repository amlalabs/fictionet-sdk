import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"

package interfaceByteStream where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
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
