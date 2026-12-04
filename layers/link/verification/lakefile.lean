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

-- The hand-written proofs: module path is file path, every file under LinkLayer/.
@[default_target] lean_lib LinkLayer where
  globs := #[.andSubmodules `LinkLayer]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetLayerLink where
  srcDir := "generated"
