import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require pzProofs from "../../../pz/verification"
require protoUdpSpec from "../../../rfc/udp"

package protoUdp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoUdp

@[default_target] lean_lib FictionetProtoUdpPz

@[default_target] lean_lib UdpHeader

@[default_target] lean_lib UdpRfc
