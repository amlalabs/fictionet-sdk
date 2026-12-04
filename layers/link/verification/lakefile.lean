import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-link`).
require core from "../../../base/core/verification"
require interfaceFrames from "../../../interfaces/frames/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfacePackets from "../../../interfaces/packets/verification"
require layerLinkRfcForm from "rfc-form"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require protoLink from "../../../protocols/link/verification"
require rfcLink from "../../../rfc/link"

package layerLink where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib layerLinkModules where
  roots := #[
    `LinkStationSend,
    `LinkNdHostRfc,
    `LinkLayerState,
    `LinkLayerOptions,
    `LinkLayerReceive,
    `LinkLayerArp,
    `LinkLayerNdWire,
    `LinkLayerNdCore,
    `LinkLayerProgress,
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

-- The link's calls against rfc/link's station rules (layers/link/verification/rfc-form).

-- IPv6 Neighbor Discovery against rfc/link's LinkNdHost.

-- Full Link layer refinement against rfc/link (Link.Calls.rfc).

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetLayerLink where
  srcDir := "generated"
