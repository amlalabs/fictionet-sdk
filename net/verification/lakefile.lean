import Lake
open Lake DSL

-- Verification package for the `fictionet-net` facade over `fictionet-stack`.
require core from "../../base/core/verification"
require codec from "../../base/codec/verification"
require pz from "../../base/pz/verification"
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
require stack from "../../stack/verification"

package net where
  leanOptions := #[⟨`warningAsError, true⟩]

-- Facade clock forwarding, O1/O2 slot-dispatch soundness, wake/config-gen
-- invariants, and zero-copy poll/egress bounds safety over `FictionetStack`.
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib netModules where
  roots := #[
    `NetFacade,
    `NetInstallRoutes,
    `NetTopCore,
    `NetTop]

-- Core constructor decomposition, seam bridges, and parameterized four-layer
-- stack theorems (`Stack.new` ↔ `Link.new` + `Ip.build`, `key_of_seed`,
-- `StackOnTime`, `net_meets_rfc_of_link`, `net_on_time_of_link`).

-- Top-level composed stack theorems (`net_meets_rfc`, `net_on_time`, and
-- open-API variants) plugging `LinkLayerNdBridge.link_meets_rfc` into `NetTopCore`.
