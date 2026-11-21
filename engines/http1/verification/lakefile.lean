import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-http1`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require codecProofs from "../../../codec/verification"
require coreProofs from "../../../core/verification"
require interfaceByteStream from "../../../interfaces/byte-stream/verification"
require protoHttp1 from "../../../protocols/http1/verification"

package engineHttp1 where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineHttp1
