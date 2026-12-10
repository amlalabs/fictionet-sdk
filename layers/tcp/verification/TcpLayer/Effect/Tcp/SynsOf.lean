import FictionetLayerTcp.Groups.syns_of

/-! # `syns_of`, the one place proofs read it

What IP's verdicts on the datagram `d` let TCP do with a SYN it carries. A
SYN is ignored when IP says it is addressed to a broadcast address (a
directed broadcast, or a frame not sent to this host alone) or comes from a
source invalid as a source (a directed broadcast, or an IPv6 anycast
address). The addresses themselves TCP tests on the segment's network
(`syn_ignored`).

`syns_of_eq` states what the call answers. It is the only
proof that unfolds `fictionet_layer_tcp.syns_of`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `syns_of`: ignored when the datagram is to a broadcast or multicast
address, or from a directed-broadcast or anycast source; taken otherwise. -/
theorem syns_of_eq (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    syns_of d = ok (if (d.directed_broadcast || (match d.link with
        | .Unicast => false
        | _ => true)) || (d.source_directed_broadcast || d.source_anycast)
      then Syns.Ignored else Syns.Taken) := by
  unfold fictionet_layer_tcp.syns_of
  cases d.link <;> by_cases h1 : d.directed_broadcast <;> by_cases h2 : d.source_directed_broadcast <;>
    by_cases h3 : d.source_anycast <;> simp [h1, h2, h3]

end TcpEffect
