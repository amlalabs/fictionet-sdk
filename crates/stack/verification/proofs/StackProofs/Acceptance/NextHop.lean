import Link.Spec.Wire.NoVlan
import StackProofs.Acceptance.Program

/-! # The hardware address of an IPv4 frame, by the program's calls and the wire

`RightStation` reads a frame that goes out over Ethernet with an IPv4 packet. Its hardware address is

* the one of all stations for a broadcast (RFC 894: "The broadcast Internet address ... should be mapped to the
  broadcast Ethernet address"), and for a group the one RFC 1112 6.4 makes of its low 23 bits;
* else an address that somebody gave for the next hop: the program by `learn_neighbour4`, or an ARP packet that came
  (RFC 826). The next hop is the destination itself on the network of the source address (RFC 1122 3.3.1.1: "If the
  IP destination address bits extracted by the address mask match the IP source address bits extracted by the same
  mask, then the destination is on the corresponding connected network, and the datagram is to be transmitted
  directly to the destination host"), and with an end in 169.254/16 (RFC 3927 2.7). Else it is the router of a
  route the program set: of the longest prefix among those that lead there now.

An ICMP message is made with its route, as Linux looks the route up once for a packet: one that waited, for the link
address of its hop, for a place among the neighbours or for the device, may go there when the route has expired
since. So its route may be one that led at an earlier time, but not before the call in which the frame that it
answers came (`RepliesTo`). The packets of UDP and TCP go by the routes of now.

Not asked: which of two hardware addresses that came for one hop is the one in force (Link's rules judge it); the hop
of a frame whose source the interface does not hold now; anything after an ICMP Redirect came, which changes the hop of
a path; and IPv6. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

/-- The route leads to `dst` at the time `clock`. Its expiry counts in whole milliseconds, as `Route` says. -/
def Leads (clock : Int) (dst : Nat) (r : GivenRoute) : Prop :=
  isV6 r.cidr.address = false ∧ isV6 r.via_router = false ∧ valueOf r.via_router ≠ 0 ∧ r.cidr.length.val ≤ 32 ∧
  (∀ t, r.expires_at = some t → clock.toNat / 1000 ≤ t.val.toNat / 1000) ∧
  Shares false (valueOf r.cidr.address, r.cidr.length.val) dst

/-- `dst` is on the link for a packet from `src`. -/
def Straight (held : List (Nat × Nat)) (src dst : Nat) : Prop :=
  src / 2 ^ 16 = 0xa9fe ∨ dst / 2 ^ 16 = 0xa9fe ∨ ∃ c ∈ held, c.1 = src ∧ Shares false c dst

/-- `hop` is where a packet from `src` to the station `dst` goes first. -/
def NextHop (held : List (Nat × Nat)) (routes : List GivenRoute) (clock : Int) (src dst hop : Nat) : Prop :=
  (Straight held src dst ∧ hop = dst) ∨
  (¬ Straight held src dst ∧ ∃ r ∈ routes, Leads clock dst r ∧ hop = valueOf r.via_router ∧
    ∀ other ∈ routes, Leads clock dst other → other.cidr.length.val ≤ r.cidr.length.val)

/-- What an ARP packet in the frame says of its sender. -/
def claims (frame : List U8) : Option (Nat × List U8) :=
  match _root_.Link.Eth.carried (frame.map _root_.Link.ofWire) with
  | some (type, packet) =>
    if type = _root_.Link.Eth.etherTypeArp then
      some (_root_.Link.be32At packet 14, ((packet.drop 8).take 6).map _root_.Link.toWire)
    else none
  | none => none

/-- The broadcast address of a network of the interface or of 169.254/16 (RFC 3927 2.6.2), or 255.255.255.255. -/
def ToAll (held : List (Nat × Nat)) (dst : Nat) : Prop :=
  dst = 2 ^ 32 - 1 ∨ dst = 0xa9feffff ∨ ∃ c ∈ held, c.2 < 31 ∧ Shares false c dst ∧ dst % 2 ^ (32 - c.2) = 2 ^ (32 - c.2) - 1

/-- The hardware address of a group: "placing the low-order 23-bits of the IP address into the low-order 23 bits of the
Ethernet multicast address 01-00-5E-00-00-00 (hex)" (RFC 1112 6.4). -/
def groupStation (dst : Nat) : List Nat := [1, 0, 0x5e, dst / 2 ^ 16 % 128, dst / 2 ^ 8 % 256, dst % 256]

/-- The ICMP message in `frame` answers the packet in `came`. It goes to the sender of the packet: for an error "The
source network and address from the original datagram's data", and "The address of the source in an echo message will be
the destination of the echo reply message" (RFC 792). An Echo Reply has the identifier and the sequence number of the
request, and every error "includes the Internet header" of the packet (RFC 1122 3.2.2), of which the Identification is
read. A fragment after the first has neither. -/
def RepliesTo (came frame : List U8) : Prop :=
  let message := 14 + octet frame 14 % 16 * 4
  ∃ packet, _root_.Link.Eth.carried (came.map _root_.Link.ofWire) = some (_root_.Link.Eth.etherTypeIPv4, packet) ∧
    _root_.Link.be32At packet 12 = long frame 30 ∧
    (word frame 20 % 2 ^ 13 = 0 →
      if octet frame message = 0 then
        _root_.Link.be32At packet (_root_.Link.byteAt packet 0 % 16 * 4 + 4) = long frame (message + 4)
      else _root_.Link.be16At packet 4 = word frame (message + 12))

open Classical in
/-- The frame with an IPv4 packet goes to the right station. `g` is what the program knew before the call. -/
def RightStation (g : Program) (step : Step) (frame : List U8) : Prop :=
  let held := heldBy step.addressing false
  let src := long frame 26
  let dst := long frame 30
  if ToAll held dst then (frame.take 6).map (·.val) = List.replicate 6 255
  else if dst / 2 ^ 28 = 14 then (frame.take 6).map (·.val) = groupStation dst
  else ∃ hop, (hop, frame.take 6) ∈ g.named ++ (g.got.map Prod.snd ++ step.read).filterMap claims ∧
    (NextHop held g.routes step.now src dst hop ∨
      (octet frame 23 = 1 ∧ ∃ came ∈ g.got ++ step.read.map (step.now, ·), RepliesTo came.2 frame ∧
        ∃ made ≥ came.1, made ≤ step.now ∧ NextHop held g.routes made src dst hop))

/-- The frame brings an ICMP Redirect (RFC 792, type 5). -/
def Redirects (frame : List U8) : Prop :=
  ∃ packet, _root_.Link.Eth.carried (frame.map _root_.Link.ofWire) = some (_root_.Link.Eth.etherTypeIPv4, packet) ∧
    _root_.Link.byteAt packet 9 = 1 ∧ _root_.Link.byteAt packet (_root_.Link.byteAt packet 0 % 16 * 4) = 5

/-- Every IPv4 packet from an address of the interface goes to the right station. -/
def StationsRight (s : Settings) (g : Program) (step : Step) : Prop :=
  s.medium = .Ethernet → (∀ f ∈ g.got.map Prod.snd ++ step.read, ¬ Redirects f) → ∀ frame ∈ step.wrote, word frame 12 = 0x0800 →
    long frame 26 ∈ (heldBy step.addressing false).map Prod.fst → RightStation g step frame

end StackAccept
