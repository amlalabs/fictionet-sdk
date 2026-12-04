import Lake
open Lake DSL

-- TCP's RFC spec read as core's `Rfc` (`RfcRefines.lean`), as the RFC spec is, and the
-- witnesses of that reading. Nothing in it reads the layer's proofs.
require core from "../../../../base/core/verification"
require interfaceDatagrams from "../../../../interfaces/datagrams/verification"
require interfaceStreams from "../../../../interfaces/streams/verification"
require layerIpRfcForm from "../../../ip/verification/rfc-form"
require rfcAddresses from "../../../../rfc/addresses"
require rfcIp from "../../../../rfc/ip"
require rfcTcp from "../../../../rfc/tcp"

package layerTcpRfcForm where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib layerTcpRfcFormModules where
  roots := #[
    `IpHostPmtuWitnesses,
    `RfcFormTcp,
    `RfcFormTcpHost,
    `RfcFormTcpCalls,
    `RfcFormTcpUniq,
    `RfcFormTcpReading,
    `RfcFormTcpHeldReadings,
    `RfcFormTcpR3Witnesses]
