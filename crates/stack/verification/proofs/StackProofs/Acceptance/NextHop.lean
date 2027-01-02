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
  route the program set: of the longest prefix among those that lead there now. Or it is the router that this one named for
  the destination in an ICMP Redirect that came, or the one that router named, and so on (`GoesBy`).

A Redirect counts only for the destination it quotes, and only from the router that the host uses for it. A Redirect "SHOULD
be silently discarded if the new gateway address it specifies is not on the same connected (sub-) net through which the
Redirect arrived ..., or if the source of the Redirect is not the current first-hop gateway for the specified destination"
(RFC 1122 3.2.2.2). The second half is asked here and the first is not: Linux asks it only with `shared_media` off, and it is on
by default (`__ip_do_redirect`). Our stack asks both. A host that follows no Redirect passes: the routes alone are right
here at all times.

An ICMP message is made with its route, as Linux looks the route up once for a packet: one that waited, for the link
address of its hop, for a place among the neighbours or for the device, may go there when the route has expired
since. So its route may be one that led at an earlier time, but not before the call in which the frame that it
answers came (`RepliesTo`). The packets of UDP and TCP go by the routes of now.

A fragment after the first goes where the one before it went, whatever the routes and the addresses are now: "The IP layer chooses
the correct next hop for each datagram it sends" (RFC 1122 3.3.1), and Linux chooses it before it cuts the datagram (`GoesAlong`).
So none goes of a datagram of which no fragment went before.

Not asked: which of two hardware addresses that came for one hop is the one in force (Link's rules judge it); the hop
of a frame whose source the interface does not hold now; of a Redirect its checksum, its code, the source and the type of service
that it quotes, and when it came. IPv6 is in `NextHop6.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.given (GivenRoute)

set_option autoImplicit false

namespace StackAccept

/-- The route leads to `dst` at the time `clock`. Its expiry counts in whole milliseconds, as `Route` says. -/
def Leads (clock : Int) (dst : Nat) (r : GivenRoute) : Prop :=
  isV6 r.cidr.address = false ∧ isV6 r.via_router = false ∧ valueOf r.via_router ≠ 0 ∧ r.cidr.length.val ≤ 32 ∧
  (∀ t, r.expires_at = some t → clock.toNat / 1000 ≤ t.micros.val / 1000) ∧
  Shares false (valueOf r.cidr.address, r.cidr.length.val) dst

/-- `dst` is on the link for a packet from `src`. -/
def Straight (held : List (Nat × Nat)) (src dst : Nat) : Prop :=
  src / 2 ^ 16 = 0xa9fe ∨ dst / 2 ^ 16 = 0xa9fe ∨ ∃ c ∈ held, c.1 = src ∧ Shares false c dst

/-- `hop` is where a packet from `src` to the station `dst` goes first. -/
def NextHop (held : List (Nat × Nat)) (routes : List GivenRoute) (clock : Int) (src dst hop : Nat) : Prop :=
  (Straight held src dst ∧ hop = dst) ∨
  (¬ Straight held src dst ∧ ∃ r ∈ routes, Leads clock dst r ∧ hop = valueOf r.via_router ∧
    ∀ other ∈ routes, Leads clock dst other → other.cidr.length.val ≤ r.cidr.length.val)

/-- One of the frames `came` brings an ICMP Redirect in which the router `from_` says that datagrams to `dst` go by `to_`: type 5,
"Gateway Internet Address", "Internet Header + 64 bits of Original Data Datagram" (RFC 792). The first fragment of a Redirect
may end before the quoted destination, which then came in another. -/
def RedirectedTo (came : List (List U8)) (dst from_ to_ : Nat) : Prop :=
  ∃ frame ∈ came, ∃ packet, _root_.Link.Eth.carried (frame.map _root_.Link.ofWire) = some (_root_.Link.Eth.etherTypeIPv4, packet) ∧
    let message := (packet.take (_root_.Link.be16At packet 2)).drop (_root_.Link.byteAt packet 0 % 16 * 4)
    _root_.Link.byteAt packet 9 = 1 ∧ _root_.Link.be16At packet 6 % 2 ^ 13 = 0 ∧ _root_.Link.byteAt message 0 = 5 ∧
      _root_.Link.be32At packet 12 = from_ ∧ 8 ≤ message.length ∧ _root_.Link.be32At message 4 = to_ ∧
      (28 ≤ message.length ∧ _root_.Link.be32At message 24 = dst ∨
        _root_.Link.be16At packet 6 / 2 ^ 13 % 2 = 1 ∧ message.length < 28)

/-- `hop` is where a packet from `src` to the station `dst` goes first, by the routes and the Redirects that came. -/
def GoesBy (came : List (List U8)) (held : List (Nat × Nat)) (routes : List GivenRoute) (clock : Int) (src dst hop : Nat) :
    Prop :=
  ∃ first, NextHop held routes clock src dst first ∧
    (hop = first ∨ ¬ Straight held src dst ∧ Relation.TransGen (RedirectedTo came dst) first hop)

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
read. `frame` has the first fragment of the message, or all of it. -/
def RepliesTo (came frame : List U8) : Prop :=
  let message := 14 + octet frame 14 % 16 * 4
  ∃ packet, _root_.Link.Eth.carried (came.map _root_.Link.ofWire) = some (_root_.Link.Eth.etherTypeIPv4, packet) ∧
    _root_.Link.be32At packet 12 = long frame 30 ∧
    if octet frame message = 0 then
      _root_.Link.be32At packet (_root_.Link.byteAt packet 0 % 16 * 4 + 4) = long frame (message + 4)
    else _root_.Link.be16At packet 4 = word frame (message + 12)

/-- The two frames carry fragments of one datagram, for all that their headers say: "The internet identification field (ID) is used
together with the source and destination address, and the protocol fields, to identify datagram fragments for reassembly" (RFC 791
3.2). -/
def OfOneDatagram (a b : List U8) : Prop :=
  word a 12 = 0x0800 ∧ word b 12 = 0x0800 ∧ word a 18 = word b 18 ∧ octet a 23 = octet b 23 ∧ long a 26 = long b 26 ∧ long a 30 =
      long b 30

/-- The frame goes to every station of the link. -/
def ToEvery (frame : List U8) : Prop := (frame.take 6).map (·.val) = List.replicate 6 255

/-- `frame`, a fragment after the first of its datagram, goes to the hop of the one before it: to the same station, or to one that
`claimed` has for the same hop. The station is that of the hop now. So where the hop is the destination, and this became a broadcast
address of the networks `held` between the two frames, or is none any more, one of them goes to every station and the other to the
one of the destination. And no frame goes to every station for a destination that is no broadcast address: "When a host sends a
datagram to a link-layer broadcast address, the IP destination address MUST be a legal IP broadcast or IP multicast address" (RFC
1122 3.3.6). Of the frames `sent` before, `earlier` is the last with a fragment of that datagram, and more were to come after it.

Two things are allowed that the frames cannot tell from the right one. Two hops that have one station are not told apart. And a
later fragment may follow an older datagram with the same Identification and the same ends, if none of its own went before; how soon
an Identification comes again is for IP's rules (`rfc/ip/DEVIATIONS.md`). -/
def GoesAlong (held : List (Nat × Nat)) (claimed : List (Nat × List U8)) (sent : List (List U8)) (frame : List U8) : Prop :=
  ∃ before earlier after, sent = before ++ earlier :: after ∧ (∀ x ∈ after, ¬ OfOneDatagram x frame) ∧ OfOneDatagram earlier frame ∧
    word earlier 20 / 2 ^ 13 % 2 = 1 ∧
    let dst := long frame 30
    ((frame.take 6 = earlier.take 6 ∧ (ToEvery frame → ToAll held dst)) ∨
      (∃ hop, (hop, earlier.take 6) ∈ claimed ∧ (hop, frame.take 6) ∈ claimed) ∨
      (ToEvery earlier ∧ ¬ ToAll held dst ∧ (dst, frame.take 6) ∈ claimed) ∨
      ((dst, earlier.take 6) ∈ claimed ∧ ToAll held dst ∧ ToEvery frame))

open Classical in
/-- The frame with an IPv4 packet goes to the right station. `g` is what the program knew before the call, and `before` the frames
that the call wrote before this one. -/
def RightStation (g : Program) (step : Step) (before : List (List U8)) (frame : List U8) : Prop :=
  let held := heldBy step.addressing false
  let src := long frame 26
  let dst := long frame 30
  let came := g.got.map Prod.snd ++ step.read
  let claimed := g.named ++ came.filterMap claims
  if word frame 20 % 2 ^ 13 ≠ 0 then GoesAlong held claimed (g.sent.map Prod.snd ++ before) frame
  else if ToAll held dst then ToEvery frame
  else if dst / 2 ^ 28 = 14 then (frame.take 6).map (·.val) = groupStation dst
  else ∃ hop, (hop, frame.take 6) ∈ claimed ∧
    (GoesBy came held g.routes step.now src dst hop ∨
      (octet frame 23 = 1 ∧ ∃ asked ∈ g.got ++ step.read.map (step.now, ·), RepliesTo asked.2 frame ∧
        ∃ made ≥ asked.1, made ≤ step.now ∧ GoesBy came held g.routes made src dst hop))

/-- Every IPv4 packet from an address of the interface goes to the right station. -/
def StationsRight (s : Settings) (g : Program) (step : Step) : Prop :=
  s.medium = .Ethernet →
    ∀ before frame after, step.wrote = before ++ frame :: after → word frame 12 = 0x0800 →
      long frame 26 ∈ (heldBy step.addressing false).map Prod.fst → RightStation g step before frame

end StackAccept
