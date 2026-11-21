import Lake
open Lake DSL

-- What the TCP wire codec's translation does, proved over it.
require protoTcp from ".."
require codecMeaning from "../../../../codec/verification/meaning"
require protoTcpSpec from "../../../../rfc/tcp"
require rfcForm from "../../../../core/verification/rfc-form"

package tcpWireProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib TcpHeaderRun

-- Started, not built and not a default target: `segment::options` and its
-- parts against rfc/tcp's `parseOptions`. Proofs are paused until the TCP
-- code is frozen.
lean_lib TcpSegment
