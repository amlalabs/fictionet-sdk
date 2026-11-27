import Lake
open Lake DSL

-- Each RFC spec of the network stack read as core's `Rfc` (`RfcRefines.lean`),
-- as the RFC spec is, and a worked engine spec that refines one of them.
require coreProofs from ".."
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceDatagramsWithPorts from "../../../interfaces/datagrams-with-ports/verification"
require interfaceFrames from "../../../interfaces/frames/verification"
require interfacePackets from "../../../interfaces/packets/verification"
require interfaceStreams from "../../../interfaces/streams/verification"
require linkSpec from "../../../rfc/link"
require protoUdpSpec from "../../../rfc/udp"
require protoIpSpec from "../../../rfc/ip"
require protoTcpSpec from "../../../rfc/tcp"
require routerRfcSpec from "../../../rfc/router"
-- The tags `#stack_shape_report` reads (`RfcTags.lean`).
require rfcAcceptance from "../rfc-acceptance"

package rfcForm where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib RfcFormLink
@[default_target] lean_lib RfcFormLinkStation
@[default_target] lean_lib RfcFormLinkCalls
@[default_target] lean_lib RfcFormLinkReading
@[default_target] lean_lib RfcFormLinkClassWitnesses
@[default_target] lean_lib RfcFormUdp
@[default_target] lean_lib RfcFormUdpReading
@[default_target] lean_lib RfcFormUdpAuditR3Witnesses
@[default_target] lean_lib RfcFormIp
@[default_target] lean_lib RfcFormIpHost
@[default_target] lean_lib RfcFormIpReading
@[default_target] lean_lib IpHostAuditR3Witnesses
@[default_target] lean_lib IpHostClassWitnesses
@[default_target] lean_lib IpHostPmtuWitnesses
@[default_target] lean_lib IpHostUnreachableWitnesses
@[default_target] lean_lib IpHostHeldTooBigWitnesses
@[default_target] lean_lib RfcFormTcp
@[default_target] lean_lib RfcFormTcpHost
@[default_target] lean_lib RfcFormTcpCalls
@[default_target] lean_lib RfcFormTcpUniq
@[default_target] lean_lib RfcFormTcpReading
@[default_target] lean_lib RfcFormTcpHeldReadings
@[default_target] lean_lib RfcFormTcpR3Witnesses
@[default_target] lean_lib RfcFormRouter

