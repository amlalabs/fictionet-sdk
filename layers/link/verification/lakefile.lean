import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-link`).
require coreProofs from "../../../core/verification"
require interfaceFrames from "../../../interfaces/frames/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfacePackets from "../../../interfaces/packets/verification"
require rfcForm from "../../../core/verification/rfc-form"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require protoLink from "../../../protocols/link/verification"
require linkSpec from "../../../rfc/link"

package layerLink where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib layerLinkModules where
  roots := #[
    `FictionetLayerLink,
    `LinkStationSend,
    `LinkNdHostRfc,
    `LinkLayerState,
    `LinkLayerOptions,
    `LinkLayerReceive,
    `LinkLayerReceiveNd,
    `LinkArpCache,
    `LinkArpLearn,
    `LinkLayerArp,
    `LinkLayerNdWire,
    `LinkNdVictim,
    `LinkNdOwedFrame,
    `LinkLayerNdCore,
    `LinkLayerProgress,
    `LinkLayerEthDecodeMax,
    `LinkLayerEthArrive,
    `LinkLayerNdRecv,
    `LinkLayerBareIp,
    `LinkLayerWakeProgress,
    `LinkLayerResCap,
    `LinkLayerTop,
    `LinkLayerNdBridgeBase,
    `LinkLayerNdBridgeOps,
    `LinkLayerNdBridgeArrive,
    `LinkLayerNdBridge]

-- The link's calls against rfc/link's station rules (core/verification/rfc-form).

-- IPv6 Neighbor Discovery against rfc/link's LinkNdHost.

-- Full Link layer refinement against rfc/link (Link.Calls.rfc).
