import Lake
open Lake DSL

-- IP's RFC spec read as core's `Rfc` (`RfcRefines.lean`), as the RFC spec is, and the
-- witnesses of that reading. Nothing in it reads the layer's proofs.
require core from "../../../../base/core/verification"
require interfaceDatagrams from "../../../../interfaces/datagrams/verification"
require interfacePackets from "../../../../interfaces/packets/verification"
require rfcIp from "../../../../rfc/ip"
require rfcRouter from "../../../../rfc/router"

package layerIpRfcForm where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib layerIpRfcFormModules where
  roots := #[
    `RfcFormIp,
    `RfcFormIpHost,
    `RfcFormIpReading,
    `IpHostAuditR3Witnesses,
    `IpHostClassWitnesses,
    `IpHostUnreachableWitnesses,
    `IpHostHeldTooBigWitnesses,
    `RfcFormRouter]
