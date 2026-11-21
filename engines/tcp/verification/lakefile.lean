import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-tcp`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require codecProofs from "../../../codec/verification"
require coreProofs from "../../../core/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceStreams from "../../../interfaces/streams/verification"
require protoTcp from "../../../protocols/tcp/verification"

package engineTcp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineTcp
