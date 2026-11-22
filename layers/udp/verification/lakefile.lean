import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-udp`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceDatagramsWithPorts from "../../../interfaces/datagrams-with-ports/verification"
require protoUdp from "../../../protocols/udp/verification"
require protoUdpSpec from "../../../rfc/udp"
require rfcForm from "../../../core/verification/rfc-form"

package layerUdp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetLayerUdp

-- The layer against rfc/udp: a datagram from IP (`take`, `arrive`) and a
-- datagram sent (`prepare`, `emit`).
@[default_target] lean_lib UdpLayerRfc

-- What the layer may send, against rfc/udp.
@[default_target] lean_lib UdpLayerSend

-- The layer's own calls (bind), against rfc/udp.
@[default_target] lean_lib UdpLayerCalls

-- The layer in the call form (pieces of the top theorem).
@[default_target] lean_lib UdpLayerTop

-- How a queue lays its runs out in its ring of octets.
@[default_target] lean_lib UdpRing

-- A translated queue as a list of entries.
@[default_target] lean_lib UdpQueue

-- The layer's state read as rfc/udp's host.
@[default_target] lean_lib UdpLayerSim
