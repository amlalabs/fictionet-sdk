import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require rfcUdp from "../../../rfc/udp"

package protoUdp where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoUdpModules where
  roots := #[
    `FictionetProtoUdpPz,
    `UdpHeader,
    `UdpRfc,
    `UdpDatagram,
    `UdpContext,
    `UdpTunnelCodec]

-- Whole datagrams (`datagram.rs`): read, the checksum and write, each stated
-- as the translated Rust meeting the UDP spec.

-- Context-aware UDP datagram rules (`datagram.rs`): reception, tunnel port
-- enablement, zero-checksum rules, specific-destination delivery, sending
-- recommendations, and ICMPv6 origin checks.

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoUdp where
  srcDir := "generated"
