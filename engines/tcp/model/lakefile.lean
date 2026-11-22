import Lake
open Lake DSL

-- The TCP engine model: one TCP host as a clean executable state machine,
-- on the same shared records the Rust TCP takes and gives (the datagrams
-- interface below, the many-streams interface above, through their Aeneas
-- translations), with packet contents as octets. Its proofs are against
-- `rfc/tcp` through core's form (`RfcRefines.lean`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require protoTcpSpec from "../../../rfc/tcp"
require rfcForm from "../../../core/verification/rfc-form"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceStreams from "../../../interfaces/streams/verification"
require engineTcp from "../verification"

package tcpModel where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib TcpModel
