import Lake
open Lake DSL

-- Link's RFC spec read as core's `Rfc` (`RfcRefines.lean`), as the RFC spec is, and the
-- witnesses of that reading. Nothing in it reads the layer's proofs.
require core from "../../../../base/core/verification"
require interfaceDatagrams from "../../../../interfaces/datagrams/verification"
require interfaceFrames from "../../../../interfaces/frames/verification"
require interfacePackets from "../../../../interfaces/packets/verification"
require rfcLink from "../../../../rfc/link"
require toolsAcceptance from "../../../../tools/lean/acceptance"

package layerLinkRfcForm where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib layerLinkRfcFormModules where
  roots := #[
    `RfcFormLink,
    `RfcFormLinkStation,
    `RfcFormLinkCalls,
    `RfcFormLinkReading,
    `RfcFormLinkClassWitnesses]
