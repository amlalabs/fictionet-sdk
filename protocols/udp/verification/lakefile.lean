import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require protoUdpSpec from "../../../rfc/udp"

package protoUdp where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoUdpModules where
  roots := #[
    `FictionetProtoUdp,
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
