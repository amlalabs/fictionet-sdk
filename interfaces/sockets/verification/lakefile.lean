import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require interfaceByteStream from "../../byte-stream/verification"
require interfaceDatagrams from "../../datagrams/verification"
require interfaceDatagramsWithPorts from "../../datagrams-with-ports/verification"
require interfaceStreams from "../../streams/verification"

package interfaceSockets where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceSockets
