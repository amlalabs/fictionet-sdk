import FictionetLayerIp

/-! # IPv6 only at an interface made with an MTU of 1280 or more

"IPv6 requires that every link in the Internet have an MTU of 1280 octets or greater. This is known as the IPv6 minimum link MTU."
(RFC 8200 5.) An **open condition** of the rules on IPv6 packets that arrive, written once here. The theorem on the stack must show
that the stack keeps it, at every call it makes to IP. A program that uses IP alone has to keep it itself.

`mtu` is the MTU the interface was MADE WITH: IP holds it in its configuration, and its room for fragments follows from it. It is not
the MTU the link has at the moment, which a router or a driver may lower. -/

open Aeneas.Std

set_option autoImplicit false

namespace IpLayerAcceptance.Runs

/-- What the link hands IP of IPv6: a packet, the news of an address, or the parameters of its link. IP holds an IPv6 address only
after such news (`Assigned`), one the user configured too: `configure` alone gives IP none. -/
def OfSix {B : Type} : fictionet_interface_packets.ToIp B → Prop
  | .Packet (.Ipv6 _ _) | .Parameters _ | .Address _ => True
  | _ => False

/-- The condition on what the link hands IP. -/
def Ipv6OnlyFrom1280 {B : Type} (mtu : Usize) (b : fictionet_interface_packets.ToIp B) : Prop := OfSix b → 1280 ≤ mtu.val

end IpLayerAcceptance.Runs
