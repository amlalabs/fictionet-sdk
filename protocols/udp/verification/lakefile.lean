import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require protoUdpSpec from "../../../rfc/udp"

package protoUdp where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoUdp

@[default_target] lean_lib FictionetProtoUdpPz

@[default_target] lean_lib UdpHeader

@[default_target] lean_lib UdpRfc

-- Whole datagrams (`datagram.rs`): read, the checksum and write, each stated
-- as the translated Rust meeting the UDP spec.
@[default_target] lean_lib UdpDatagram

-- Context-aware UDP datagram rules (`datagram.rs`): reception, tunnel port
-- enablement, zero-checksum rules, specific-destination delivery, sending
-- recommendations, and ICMPv6 origin checks.
@[default_target] lean_lib UdpContext
@[default_target] lean_lib UdpTunnelCodec
