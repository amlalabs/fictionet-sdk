import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-link`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require codecProofs from "../../../codec/verification"
require coreProofs from "../../../core/verification"
require interfaceFrames from "../../../interfaces/frames/verification"
require interfacePackets from "../../../interfaces/packets/verification"
require protoLink from "../../../protocols/link/verification"
require pzProofs from "../../../pz/verification"

package engineLink where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineLink
