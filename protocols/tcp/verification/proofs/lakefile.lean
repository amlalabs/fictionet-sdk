import Lake
open Lake DSL

-- What the TCP header parser's translation does, proved over it.
require protoTcp from ".."
require codecMeaning from "../../../../codec/verification/meaning"

package tcpWireProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib TcpHeaderRun
