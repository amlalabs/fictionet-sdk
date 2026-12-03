import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-ip`).
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require interfacePackets from "../../../interfaces/packets/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require protoIpSpec from "../../../rfc/ip"
require protoIp from "../../../protocols/ip/verification"
require rfcForm from "../../../core/verification/rfc-form"

package layerIp where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib layerIpModules where
  roots := #[
    `FictionetLayerIp,
    `IpLayerReassembleEcn,
    `IpLayerReassembleBase,
    `IpLayerReassembleKeys,
    `IpLayerReassembleMarks,
    `IpLayerReassembleLayout,
    `IpLayerReassembleInv,
    `IpLayerReassemblePages,
    `IpLayerReassembleFrame,
    `IpLayerReassembleNew,
    `IpLayerReassembleSlots,
    `IpLayerReassembleSlotOps,
    `IpLayerReassembleOpen,
    `IpLayerReassembleClear,
    `IpLayerReassembleFree,
    `IpLayerReassembleUnit,
    `IpLayerReassembleHold,
    `IpLayerReassembleFind,
    `IpLayerReassembleCovered,
    `IpLayerReassembleAssemble,
    `IpLayerReassemblePlace,
    `IpLayerReassembleDrain,
    `IpLayerReassemble,
    `IpLayerPads,
    `IpLayerWire,
    `IpLayerRuns,
    `IpLayerSound,
    `IpLayerPmtuLemmas,
    `IpLayerPmtu4,
    `IpLayerPmtu,
    `IpLayerHost,
    `IpLayerQueue,
    `IpLayerReplySlot,
    `IpLayerSourceRoute,
    `IpLayerReroute,
    `IpLayerDropTo,
    `IpLayerSend,
    `IpLayerRedirect,
    `IpLayerV4Base,
    `IpLayerV4Route,
    `IpLayerV4Echo,
    `IpLayerV4Deliver,
    `IpLayerV4Refused,
    `IpLayerV4Timeout,
    `IpLayerV4Reasm,
    `IpLayerV4EndSlot,
    `IpLayerV4Arrive,
    `IpLayerV4,
    `IpLayerV6Base,
    `IpLayerFrontFitting,
    `IpLayerV6Field,
    `IpLayerV6Send,
    `IpLayerV6TooBig,
    `IpLayerV6Icmp,
    `IpLayerV6Reasm,
    `IpLayerV6EndSlot,
    `IpLayerV6,
    `IpLayerRoutes,
    `IpLayerMulticast,
    `IpLayerExpire,
    `IpLayerPrepare,
    `IpLayerBuild,
    `IpLayerTop,
    `IpLayerIcmpExt]

-- Reassembly against rfc/ip (RFC 791 3.2, RFC 1122 3.3.2, RFC 3168 5.3).

-- IP asks the link for no padding (Calls.PadsNothing).

-- Foundation for IP's whole-host refinement against rfc/ip.

