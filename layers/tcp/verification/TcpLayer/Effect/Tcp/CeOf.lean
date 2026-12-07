import FictionetLayerTcp.Groups.ce_of

/-! # `ce_of`, the one place proofs read it

Whether the IP header of `d` carries the ECN Congestion Experienced
codepoint (`0b11`, RFC 3168 section 5).

`ce_of_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.ce_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `ce_of` as the translation writes it. -/
theorem ce_of_eq
    (network : fictionet_proto_tcp.segment.Network) (d : fictionet_interface_datagrams.Datagram (Slice Std.U8)) :
    fictionet_layer_tcp.ce_of network d =
      ((do
      let i := Slice.len d.packet
      if i < 2#usize
      then ok false
      else
        match network with
        | fictionet_proto_tcp.segment.Network.V4 _ _ =>
          let tos ← Slice.index_usize d.packet 1#usize
          let i1 ← lift (tos &&& 3#u8)
          ok (i1 = 3#u8)
        | fictionet_proto_tcp.segment.Network.V6 _ _ =>
          let i1 ← Slice.index_usize d.packet 0#usize
          let i2 ← lift (i1 &&& 15#u8)
          let i3 ← i2 <<< 4#i32
          let i4 ← Slice.index_usize d.packet 1#usize
          let i5 ← i4 >>> 4#i32
          let tos ← lift (i3 ||| i5)
          let i6 ← lift (tos &&& 3#u8)
          ok (i6 = 3#u8)
      ) : Result Bool) := rfl

end TcpEffect
