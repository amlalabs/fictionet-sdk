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

-- Core constructor decomposition, seam bridges, and parameterized four-layer
-- stack theorems (`Stack.new` ↔ `Link.new` + `Ip.build`, `key_of_seed`,
-- `StackOnTime`, `net_meets_rfc_of_link`, `net_on_time_of_link`).
@[default_target] lean_lib NetTopCore

-- Top-level composed stack theorems (`net_meets_rfc`, `net_on_time`, and
-- open-API variants) plugging `LinkLayerNdBridge.link_meets_rfc` into `NetTopCore`.
@[default_target] lean_lib NetTop
