import FictionetLayerTcp.Groups.PROTOCOL

/-! # `send_of`, the one place proofs read it

The SEND of a segment over `network` (RFC 1122 3.4; RFC 9293 3.9.2). Its
addresses and protocol, the default TOS and hop limit, DF set (RFC 7323
section 5.7: "The only way to protect against incorrect IP fragment
reassembly is to not allow the segments to be fragmented"), no options; the
segment's length (RFC 1122 3.4 SEND's `len`), the segment written in place
behind IP's header.

`send_of_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.send_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `send_of` as the translation writes it. -/
theorem send_of_eq
    (network : fictionet_proto_tcp.segment.Network) (len : Std.Usize) :
    fictionet_layer_tcp.send_of network len =
      ((do
      send_of_with network len 0#u8 none
      ) : Result (fictionet_interface_datagrams.IpSend Std.U32 Unit)) := rfl

end TcpEffect
