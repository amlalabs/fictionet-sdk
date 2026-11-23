import Lake
open Lake DSL

-- Verification package for the `fictionet-net` facade over `fictionet-stack`.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../core/verification"
require codecProofs from "../../codec/verification"
require pzProofs from "../../pz/verification"
require interfaceFrames from "../../interfaces/frames/verification"
require interfaceDatagrams from "../../interfaces/datagrams/verification"
require interfaceDatagramsWithPorts from "../../interfaces/datagrams-with-ports/verification"
require interfacePackets from "../../interfaces/packets/verification"
require interfaceStreams from "../../interfaces/streams/verification"
require interfaceByteStream from "../../interfaces/byte-stream/verification"
require protoLink from "../../protocols/link/verification"
require protoIp from "../../protocols/ip/verification"
require protoTcp from "../../protocols/tcp/verification"
require protoUdp from "../../protocols/udp/verification"
require layerLink from "../../layers/link/verification"
require layerIp from "../../layers/ip/verification"
require layerTcp from "../../layers/tcp/verification"
require layerUdp from "../../layers/udp/verification"
require stackProofs from "../../stack/verification"

package netProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- Facade clock forwarding, O1/O2 slot-dispatch soundness, wake/config-gen
-- invariants, and zero-copy poll/egress bounds safety over `FictionetStack`.
@[default_target] lean_lib NetFacade
