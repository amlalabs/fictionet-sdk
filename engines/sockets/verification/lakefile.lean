import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-sockets`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require interfaceDatagramsWithPorts from "../../../interfaces/datagrams-with-ports/verification"
require interfaceSockets from "../../../interfaces/sockets/verification"
require interfaceStreams from "../../../interfaces/streams/verification"

package engineSockets where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineSockets
