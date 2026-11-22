import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require codecMeaning from "../../../codec/verification/meaning"
require pzProofs from "../../../pz/verification"
require protoUdpSpec from "../../../rfc/udp"

package protoUdp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoUdp

@[default_target] lean_lib FictionetProtoUdpPz

@[default_target] lean_lib UdpHeader

@[default_target] lean_lib UdpRfc

-- Whole datagrams (`datagram.rs`): read, the checksum and write, each stated
-- as the translated Rust meeting the UDP spec.
@[default_target] lean_lib UdpDatagram
