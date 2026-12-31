import RouterAcceptance.Packets
import Ip.Spec

/-! # What a rule may change of a packet

`Rewrites p flow out`: `out` is the packet `p` made part of the conversation `flow`. Only its addresses and its ports
or identifier change, with the checksums over them, and the same in the packet that an ICMP error quotes. A wrong
checksum stays wrong (RFC 1624): the ones' complement sum of what it covers stays the same. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterAccept

/-- The protocol that `p`, a packet or the front of one, carries, and where its header starts; nothing in a later
fragment. -/
def upper (p : Octets) : Option (Nat × Nat) :=
  if IsV4 p then if pair p 6 % 0x2000 = 0 then some (byte p 9, headerLength p) else none
  else FictionetSpec.Ip.chainUpperBy true (byte p 6) 40 ((p.drop 40).map fun b => .ofNat b.val)

/-- Where `p` names the ports of its source and its destination: both in TCP and UDP. An echo request has an
identifier for its source only, and an echo reply for its destination. -/
inductive PortsAt (p : Octets) : Option Nat → Option Nat → Prop where
  | both {protocol start : Nat} (here : upper p = some (protocol, start)) (kind : protocol = 6 ∨ protocol = 17) :
      PortsAt p (some start) (some (start + 2))
  | request {protocol start : Nat} (here : upper p = some (protocol, start))
      (kind : (protocol, byte p start) = if IsV4 p then (1, 8) else (58, 128)) : PortsAt p (some (start + 4)) none
  | reply {protocol start : Nat} (here : upper p = some (protocol, start))
      (kind : (protocol, byte p start) = if IsV4 p then (1, 0) else (58, 129)) : PortsAt p none (some (start + 4))

/-- Where the checksum of the header of `protocol` at `start` is. -/
def checksumAt (protocol start : Nat) : Nat :=
  if protocol = 6 then start + 16 else if protocol = 17 then start + 6 else start + 2

/-- The octets at `i` and after it hold the port, or no side has one there and it is 0. -/
def PortIs (p : Octets) (at_ : Option Nat) (port : U16) : Prop := (at_.map (pair p)).getD 0 = port.val

/-- The checksum over `new` is as right as that over `old` was. -/
def SameSum (old new : Octets) : Prop := Wire.onesSum old % 65535 = Wire.onesSum new % 65535

/-- What the checksum of `protocol` covers of the packet `p` with its header at `start`, but for its length and
protocol: the addresses too, except for ICMP over IPv4. -/
def covered (protocol start : Nat) (p : Octets) : Octets :=
  (if protocol = 1 then [] else source p ++ destination p) ++ p.drop start

/-- `out` is `p` with the addresses `src` and `dst`, and the octets at `free` changed: every other octet is the same
but the checksums of the IPv4 header and of `protocol` at `start`, which follow. A UDP datagram without a checksum
gets none, and one that is cut off is not written. -/
structure Readdressed (protocol start : Nat) (free : Nat → Prop) (src dst p out : Octets) : Prop where
  length : out.length = p.length
  source : source out = src
  destination : destination out = dst
  same : ∀ i < p.length, ¬ free i → ¬ (if IsV4 p then 10 ≤ i ∧ i < 20 else 8 ≤ i ∧ i < 40) →
    i ≠ checksumAt protocol start → i ≠ checksumAt protocol start + 1 → byte out i = byte p i
  header : IsV4 p → SameSum (p.take (headerLength p)) (out.take (headerLength p))
  checksum : if checksumAt protocol start + 2 ≤ p.length ∧ ¬ (protocol = 17 ∧ pair p (checksumAt protocol start) = 0)
    then SameSum (covered protocol start p) (covered protocol start out)
    else pair out (checksumAt protocol start) = pair p (checksumAt protocol start)

/-- `out` is `p`, which is no ICMP error, as part of `flow`. `p` may be the front of a packet. -/
def Says (flow : flows.Flow) (p out : Octets) : Prop :=
  ∃ protocol start src dst, upper p = some (protocol, start) ∧ PortsAt p src dst ∧
    PortIs out src flow.source.port ∧ PortIs out dst flow.destination.port ∧
    Readdressed protocol start (fun i => ∃ at_, (src = some at_ ∨ dst = some at_) ∧ (i = at_ ∨ i = at_ + 1))
      (octetsOf flow.source.address) (octetsOf flow.destination.address) p out

/-- The packet of these addresses and ports in the other direction. -/
def turned (flow : flows.Flow) : flows.Flow := { flow with source := flow.destination, destination := flow.source }

/-- The address `mine` of an ICMP error after the flow it is about has `new` where it had `old`: it follows only
when that changes. -/
def follows (mine old new : Octets) : Octets := if new = old then mine else new

/-- `out` is the ICMP error `p` about a packet of `flow` turned round: the packet it quotes says so now. -/
def SaysOfQuote (flow : flows.Flow) (p out : Octets) : Prop :=
  ∃ protocol start, upper p = some (protocol, start) ∧
    (if IsV4 p then protocol = 1 ∧ byte p start ∈ [3, 4, 5, 11, 12] else protocol = 58 ∧ byte p start < 128) ∧
    Says (turned flow) (p.drop (start + 8)) (out.drop (start + 8)) ∧
    Readdressed protocol start (start + 8 ≤ ·)
      (follows (source p) (destination (p.drop (start + 8))) (octetsOf flow.source.address))
      (follows (destination p) (source (p.drop (start + 8))) (octetsOf flow.destination.address)) p out

/-- `out` is what the rule made of the packet `p`: `p` itself, or `p` as part of the flow it set. -/
def Rewrites (p : Octets) (flow : Option flows.Flow) (out : Octets) : Prop :=
  match flow with
  | none => out = p
  | some flow => Says flow p out ∨ SaysOfQuote flow p out

/-- The IP protocol number named by `p`. -/
def protocolNumber : fictionet_net.address.IpProtocol → Nat
  | .HopByHop => 0
  | .Icmp => 1
  | .Igmp => 2
  | .Tcp => 6
  | .Udp => 17
  | .Ipv6Route => 43
  | .Ipv6Frag => 44
  | .IpSecEsp => 50
  | .IpSecAh => 51
  | .Icmpv6 => 58
  | .Ipv6NoNxt => 59
  | .Ipv6Opts => 60
  | .Unknown other => other.val

/-- `p`, a packet or the front of one, can take the flow `flow`: its IP and upper headers carry ports or an echo
identifier, and `flow` keeps its protocol, address family, and unused port slot. -/
def CanSay (flow : flows.Flow) (p : Octets) : Prop :=
  (if IsV4 p then 20 ≤ headerLength p ∧ headerLength p ≤ p.length else byte p 0 / 16 = 6 ∧ 40 ≤ p.length) ∧
    ∃ protocol start src dst, upper p = some (protocol, start) ∧ PortsAt p src dst ∧
      protocolNumber flow.protocol = protocol ∧
      (if protocol = 6 ∨ protocol = 17 then start + 4 ≤ p.length else start + 8 ≤ p.length) ∧
      (octetsOf flow.source.address).length = (if IsV4 p then 4 else 16) ∧
      (octetsOf flow.destination.address).length = (if IsV4 p then 4 else 16) ∧
      (src = none → flow.source.port = 0#u16) ∧ (dst = none → flow.destination.port = 0#u16)

/-- `p` is an ICMP error whose quoted packet has the same IP version and can take `turned flow`. -/
def CanSayOfQuote (flow : flows.Flow) (p : Octets) : Prop :=
  ∃ protocol start, upper p = some (protocol, start) ∧
    (if IsV4 p then protocol = 1 ∧ byte p start ∈ [3, 4, 5, 11, 12] else protocol = 58 ∧ byte p start < 128) ∧
    start + 8 < p.length ∧ (IsV4 (p.drop (start + 8)) ↔ IsV4 p) ∧
    CanSay (turned flow) (p.drop (start + 8))

/-- `p` can take the change `flow`. -/
def CanRewrite (p : Octets) : Option flows.Flow → Prop
  | none => True
  | some flow => CanSay flow p ∨ CanSayOfQuote flow p

end RouterAccept
