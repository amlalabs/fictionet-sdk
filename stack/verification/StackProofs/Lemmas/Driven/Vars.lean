import StackProofs.Lemmas.Driven.Holds

/-! # What crossed the transports' sides, together

`TransEv` is the item type of `Joins`'s merged transport log in the driven
relation: IP's records and SEND requests, the transports' records, API
calls and refusals. -/

open fictionet_stack

namespace StackDriven

/-- What crossed the two transports' sides together, as `Rel`'s `Joins`
merges them. -/
abbrev TransEv (Q₃ X₃ Q₄ X₄ : Type) :=
  PairEv IpUp IpReq Unreachable TcpUp UdpUp fictionet_core.layer.NoUnit fictionet_core.layer.NoUnit
    fictionet_interface_streams.tcp.TcpError fictionet_interface_datagrams_with_ports.RecvError
    Q₃ Q₄ X₃ X₄ Refusal

/-- The link's relation's log of what crossed, with its own API's calls. -/
abbrev LinkH := LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer

end StackDriven
