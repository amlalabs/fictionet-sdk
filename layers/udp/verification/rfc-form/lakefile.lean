import Lake
open Lake DSL

-- UDP's RFC spec read as core's `Rfc` (`RfcRefines.lean`), as the RFC spec is, and the
-- witnesses of that reading. Nothing in it reads the layer's proofs.
require core from "../../../../base/core/verification"
require interfaceDatagramsWithPorts from "../../../../interfaces/datagrams-with-ports/verification"
require interfaceDatagrams from "../../../../interfaces/datagrams/verification"
require rfcUdp from "../../../../rfc/udp"

package layerUdpRfcForm where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib layerUdpRfcFormModules where
  roots := #[
    `RfcFormUdp,
    `RfcFormUdpReading,
    `RfcFormUdpAuditR3Witnesses]
