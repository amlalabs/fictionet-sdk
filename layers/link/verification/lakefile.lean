import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-link`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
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
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetLayerLink

-- The link's calls against rfc/link's station rules (core/verification/rfc-form).
@[default_target] lean_lib LinkStationSend

-- IPv6 Neighbor Discovery against rfc/link's LinkNdHost.
@[default_target] lean_lib LinkNdHostRfc

-- Full Link layer refinement against rfc/link (Link.Calls.rfc).
@[default_target] lean_lib LinkLayerState
@[default_target] lean_lib LinkLayerOptions
@[default_target] lean_lib LinkLayerReceive
@[default_target] lean_lib LinkLayerArp
@[default_target] lean_lib LinkLayerNdWire
@[default_target] lean_lib LinkLayerNdCore
@[default_target] lean_lib LinkLayerProgress
@[default_target] lean_lib LinkLayerEthArrive
@[default_target] lean_lib LinkLayerNdRecv
@[default_target] lean_lib LinkLayerBareIp
@[default_target] lean_lib LinkLayerWakeProgress
@[default_target] lean_lib LinkLayerResCap
@[default_target] lean_lib LinkLayerTop
@[default_target] lean_lib LinkLayerNdBridgeBase
@[default_target] lean_lib LinkLayerNdBridgeOps
@[default_target] lean_lib LinkLayerNdBridgeArrive
@[default_target] lean_lib LinkLayerNdBridge
