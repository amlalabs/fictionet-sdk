import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require codecMeaning from "../../../codec/verification/meaning"
require protoTcpSpec from "../../../rfc/tcp"
require rfcForm from "../../../core/verification/rfc-form"

package protoTcp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoTcp

-- What the TCP wire codec's translation does, proved over it.
@[default_target] lean_lib TcpHeaderRun

