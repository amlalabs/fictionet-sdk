import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-ip`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require interfacePackets from "../../../interfaces/packets/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require protoIpSpec from "../../../rfc/ip"
require protoIp from "../../../protocols/ip/verification"

package layerIp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetLayerIp

-- Reassembly against rfc/ip (RFC 791 3.2, RFC 1122 3.3.2, RFC 3168 5.3).
@[default_target] lean_lib IpLayerReassemble

-- IP asks the link for no padding (Calls.PadsNothing).
@[default_target] lean_lib IpLayerPads
