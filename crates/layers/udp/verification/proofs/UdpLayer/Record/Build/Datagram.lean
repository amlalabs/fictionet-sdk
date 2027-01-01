import FictionetInterfaceDatagrams.Groups.DatagramDelivery

/-! # The builder of `fictionet_interface_datagrams.Datagram`

The one place proofs and checks build a `Datagram` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- IP's record of a datagram it hands up: the packet, where the datagram sits in it, and how it arrived (by default a reply is allowed, from outside, not to a broadcast or anycast address). -/
@[simp] abbrev datagram
    {Pk : Type}
    (packet : Pk)
    (start : U32)
    («end» : U32)
    (specific : fictionet_interface_datagrams.Specific)
    (link : fictionet_interface_packets.LinkCast)
    (endpoints : fictionet_interface_datagrams.DatagramEndpoints)
    (delivery : fictionet_interface_datagrams.DatagramDelivery)
    (source_class : fictionet_interface_datagrams.DatagramSource)
    (traffic_class : U8)
    (reply_allowed : Bool := true)
    (directed_broadcast : Bool := false)
    (source_directed_broadcast : Bool := false)
    (from_outside : Bool := true)
    (source_anycast : Bool := false)
    (options_start : U8 := 20#u8)
    (options_apart : U16 := 0#u16) :
    fictionet_interface_datagrams.Datagram Pk :=
  { packet := packet,
    endpoints := endpoints,
    delivery := delivery,
    source_class := source_class,
    traffic_class := traffic_class,
    start := start,
    «end» := «end»,
    specific := specific,
    link := link,
    reply_allowed := reply_allowed,
    directed_broadcast := directed_broadcast,
    source_directed_broadcast := source_directed_broadcast,
    from_outside := from_outside,
    source_anycast := source_anycast,
    options_start := options_start,
    options_apart := options_apart }

end UdpBuild
