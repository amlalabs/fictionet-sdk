import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-udp`).
require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceDatagramsWithPorts from "../../../interfaces/datagrams-with-ports/verification"
require protoUdp from "../../../protocols/udp/verification"
require rfcUdp from "../../../rfc/udp"
require layerUdpRfcForm from "rfc-form"

package layerUdp where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib layerUdpModules where
  roots := #[
    `UdpLayerRfc,
    `UdpLayerSend,
    `UdpLayerCalls,
    `UdpLayerTop,
    `UdpRing,
    `UdpQueue,
    `UdpLayerSim]

-- The layer against rfc/udp: a datagram from IP (`take`, `arrive`) and a
-- datagram sent (`prepare`, `emit`).

-- What the layer may send, against rfc/udp.

-- The layer's own calls (bind), against rfc/udp.

-- The layer in the call form (pieces of the top theorem).

-- How a queue lays its runs out in its ring of octets.

-- A translated queue as a list of entries.

-- The layer's state read as rfc/udp's host.

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetLayerUdp where
  srcDir := "generated"
