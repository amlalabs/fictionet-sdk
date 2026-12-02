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
  leanOptions := #[⟨`warningAsError, false⟩, ⟨`autoImplicit, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib rfcFormModules where
  roots := #[
    `RfcFormLink,
    `RfcFormLinkStation,
    `RfcFormLinkCalls,
    `RfcFormLinkReading,
    `RfcFormLinkClassWitnesses,
    `RfcFormUdp,
    `RfcFormUdpReading,
    `RfcFormUdpAuditR3Witnesses,
    `RfcFormIp,
    `RfcFormIpHost,
    `RfcFormIpReading,
    `IpHostAuditR3Witnesses,
    `IpHostClassWitnesses,
    `IpHostPmtuWitnesses,
    `IpHostUnreachableWitnesses,
    `IpHostHeldTooBigWitnesses,
    `RfcFormTcp,
    `RfcFormTcpHost,
    `RfcFormTcpCalls,
    `RfcFormTcpUniq,
    `RfcFormTcpReading,
    `RfcFormTcpHeldReadings,
    `RfcFormTcpR3Witnesses,
    `RfcFormRouter]

