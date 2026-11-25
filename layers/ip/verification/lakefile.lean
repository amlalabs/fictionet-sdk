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
require rfcForm from "../../../core/verification/rfc-form"

package layerIp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetLayerIp

-- Reassembly against rfc/ip (RFC 791 3.2, RFC 1122 3.3.2, RFC 3168 5.3).
@[default_target] lean_lib IpLayerReassemble

-- IP asks the link for no padding (Calls.PadsNothing).
@[default_target] lean_lib IpLayerPads

-- Foundation for IP's whole-host refinement against rfc/ip.
@[default_target] lean_lib IpLayerWire
@[default_target] lean_lib IpLayerRuns
@[default_target] lean_lib IpLayerSound
@[default_target] lean_lib IpLayerPmtu
@[default_target] lean_lib IpLayerHost
@[default_target] lean_lib IpLayerQueue
@[default_target] lean_lib IpLayerReroute
@[default_target] lean_lib IpLayerDropTo
@[default_target] lean_lib IpLayerSend

@[default_target] lean_lib IpLayerRedirect
@[default_target] lean_lib IpLayerV4Base
@[default_target] lean_lib IpLayerV4Route
@[default_target] lean_lib IpLayerV4Echo
@[default_target] lean_lib IpLayerV4Deliver
@[default_target] lean_lib IpLayerV4Refused
@[default_target] lean_lib IpLayerV4Timeout
@[default_target] lean_lib IpLayerV4Reasm
@[default_target] lean_lib IpLayerV4EndSlot
@[default_target] lean_lib IpLayerV4Arrive
@[default_target] lean_lib IpLayerV4
@[default_target] lean_lib IpLayerV6Base
@[default_target] lean_lib IpLayerFrontFitting
@[default_target] lean_lib IpLayerV6Field
@[default_target] lean_lib IpLayerV6Send
@[default_target] lean_lib IpLayerV6TooBig
@[default_target] lean_lib IpLayerV6Icmp
@[default_target] lean_lib IpLayerV6Reasm
@[default_target] lean_lib IpLayerV6EndSlot
@[default_target] lean_lib IpLayerV6
@[default_target] lean_lib IpLayerRoutes
@[default_target] lean_lib IpLayerTxFrag
@[default_target] lean_lib IpLayerMulticast
@[default_target] lean_lib IpLayerExpire
@[default_target] lean_lib IpLayerPrepare
@[default_target] lean_lib IpLayerBuild
@[default_target] lean_lib IpLayerTop
@[default_target] lean_lib IpLayerIcmpExt
