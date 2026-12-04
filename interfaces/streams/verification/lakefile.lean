import Lake
open Lake DSL

require core from "../../../base/core/verification"
require interfaceByteStream from "../../byte-stream/verification"

package interfaceStreams where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib interfaceStreamsModules where
  roots := #[
    `StreamsReach,
    `StreamsPipe,
    `StreamsOver]

-- The runs of a provider of a stream's two ends, with the log of what its calls did.

-- The in-memory pipe keeps the stream promises.

-- One poll of the adapter `Over` is a run of the provider and of the user.

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetInterfaceStreams where
  srcDir := "generated"
