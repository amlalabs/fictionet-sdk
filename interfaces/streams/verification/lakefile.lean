import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require interfaceByteStream from "../../byte-stream/verification"

package interfaceStreams where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceStreams

-- The runs of a provider of a stream's two ends, with the log of what its calls did.
@[default_target] lean_lib StreamsReach

-- The in-memory pipe keeps the stream promises.
@[default_target] lean_lib StreamsPipe

-- One poll of the adapter `Over` is a run of the provider and of the user.
@[default_target] lean_lib StreamsOver
