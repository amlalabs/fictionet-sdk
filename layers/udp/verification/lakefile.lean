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

package layerUdp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetLayerUdp

-- What the layer may send, against rfc/udp.
@[default_target] lean_lib UdpLayerSend

-- The layer's own calls (bind), against rfc/udp.
@[default_target] lean_lib UdpLayerCalls
