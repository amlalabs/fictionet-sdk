import LinkProtoSpec
import StackBoundary

/-
# Link layer: station rules from the standards

Written from the standards' text alone, with no reference to any
implementation. `LinkProtoSpec` states the wire: frames, packets, message
validity and what a sender may put in the fields. This file states the
rules the standards give over a station's own tables and lifetimes: RFC
826's translation table, the on-link and routing effects of a received
Neighbor Discovery message, address lifetimes, which next hops address
resolution may run on, which received packets are authenticated, and what
a disabled interface does. Names are relative to `Link`.

| Standard section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| RFC 826, Packet Generation | A missing translation produces a broadcast request with the station's source fields and target protocol address | `Arp.IsRequest`, `Arp.Resolves`, `Arp.EthRequestEncodes` |
| RFC 826, Packet Reception | Check supported spaces; merge before target and opcode tests; add targeted sender (an add the receiver may decline); swap fields and unicast replies | `Arp.receive`, `Arp.Receives`, `Arp.EthReplyEncodes` |
| RFC 4861 4.6.2, 6.3.4 | L clear conveys no off-link conclusion and preserves prior on-link status; L set installs, refreshes or removes | `Nd.onLinkUpdate`, `Nd.OnLinkEffects`, `Nd.ReceivesWithOnLink` |
| RFC 4861 9 | Absent options cause no update; options are processed independently, in any order | `Nd.OnLinkEffects`, `Nd.ReceivesWithOnLink` |
| RFC 4861 8.2 | Routers preserve routing tables on Redirect receipt | `Nd.ReceivesWithRoutes` |
| RFC 4861 5.2 | On-link prefix matching | `Nd.matchesPrefix` |
| RFC 4861 4.6.2, 6.3.5; RFC 4862 5.5.3 | Lifetimes in seconds, infinity never expiring; a lifetime ends at its deadline | `Nd.Expiry`, `Nd.expiration`, `Nd.alive`, `Nd.remaining` |
| RFC 4862 5.5.3 c) | A prefix whose preferred lifetime exceeds its valid lifetime is ignored | `Nd.lifetimeLe` |
| RFC 4862 5.5.3 e) | The two-hour rule for the valid lifetime of an autoconfigured address, with the authenticated exception | `Nd.updatedValid` |
| RFC 4861 7.2.2; RFC 4291 2.5.2 | Address resolution is never performed on a multicast address, and the unspecified address is no neighbor's | `Nd.unspecified`, `Nd.resolvableHop` |
| RFC 4861 11.2; RFC 4862 5.5.3; RFC 8200 4; RFC 4302 3.4; RFC 4303 3.4 | A received ND packet is authenticated exactly when the security provider opened AH or ESP protection in its actual Next Header chain | `Nd.Opened` |
| RFC 4862 5.4.5 | An interface whose IP operation is disabled sends no IP packet and silently drops every IP packet received | `Nd.IpDisabled` |
| IEEE 802.3 4.2.4.1.1, 4.2.9 | A station recognizes and accepts a frame whose destination is its individual address, the broadcast address or a group address it has activated, every valid frame in promiscuous receive mode, and no other | `Eth.Recognition`, `Eth.Recognition.Recognizes` |
| RFC 1122 2.3.3, 2.4; RFC 894; RFC 2464 3; IEEE 802.3 4.2.4.1.1 | A received RFC 894 frame the station recognizes, of type 0800, goes to IP as IPv4, and one of type 86DD as IPv6, with its data whole; the receive interface to IP carries whether the frame was addressed to a link-layer broadcast address; a frame the station does not recognize goes nowhere | `Eth.cast`, `Eth.HandsUp` (`StackBoundary.IpInput`) |
| RFC 826, Packet Generation; RFC 894; RFC 1112 6.4; RFC 1122 2.3.3, 2.4 | An IPv4 datagram IP sends goes out in an RFC 894 frame to the hardware address the table gives its next hop (a host group to its mapped Ethernet multicast address), or the station broadcasts the ARP request for the next hop; no unreachable report | `Eth.SendsIpv4` |
| RFC 1122 2.4 | The send interface from IP includes the TOS field | `Eth.SendsIpv4` (`StackBoundary.Frame.tos`) |

| Standard section | SHOULD | Definition |
| --- | --- | --- |
| RFC 1122 2.3.3 | Receive RFC 1042 packets intermixed with RFC 894 packets: an IPv4 datagram in an RFC 1042 packet goes to IP too | `Eth.HandsUpRecommended` |
-/

namespace Link

/-! ## RFC 826 station model

RFC 826's own statement of Packet Generation and Packet Reception over a
translation table, for any hardware and protocol space. Table aging is not
RFC 826's: "The implementation of these is outside the scope of this
protocol". A station that speaks no protocol discards every packet ("Do I
speak the protocol in ar$pro?"). `receive` is a function of the station,
the table and the packet: the algorithm has no step that drops a packet for
lack of storage. -/

namespace Arp

/-
RFC 826, verbatim:

Packet Generation:
------------------

As a packet is sent down through the network layers, routing
determines the protocol address of the next hop for the packet
and on which piece of hardware it expects to find the station
with the immediate target protocol address.  In the case of the
10Mbit Ethernet, address resolution is needed and some lower
layer (probably the hardware driver) must consult the Address
Resolution module (perhaps implemented in the Ethernet support
module) to convert the <protocol type, target protocol address>
pair to a 48.bit Ethernet address.  The Address Resolution module
tries to find this pair in a table.  If it finds the pair, it
gives the corresponding 48.bit Ethernet address back to the
caller (hardware driver) which then transmits the packet.  If it
does not, it probably informs the caller that it is throwing the
packet away (on the assumption the packet will be retransmitted
by a higher network layer), and generates an Ethernet packet with
a type field of ether_type$ADDRESS_RESOLUTION.  The Address
Resolution module then sets the ar$hrd field to
ares_hrd$Ethernet, ar$pro to the protocol type that is being
resolved, ar$hln to 6 (the number of bytes in a 48.bit Ethernet
address), ar$pln to the length of an address in that protocol,
ar$op to ares_op$REQUEST, ar$sha with the 48.bit ethernet address
of itself, ar$spa with the protocol address of itself, and ar$tpa
with the protocol address of the machine that is trying to be
accessed.  It does not set ar$tha to anything in particular,
because it is this value that it is trying to determine.  It
could set ar$tha to the broadcast address for the hardware (all
ones in the case of the 10Mbit Ethernet) if that makes it
convenient for some aspect of the implementation.  It then causes
this packet to be broadcast to all stations on the Ethernet cable
originally determined by the routing mechanism.

Packet Reception:
-----------------

When an address resolution packet is received, the receiving
Ethernet module gives the packet to the Address Resolution module
which goes through an algorithm similar to the following.
Negative conditionals indicate an end of processing and a
discarding of the packet.

?Do I have the hardware type in ar$hrd?
Yes: (almost definitely)
  [optionally check the hardware length ar$hln]
  ?Do I speak the protocol in ar$pro?
  Yes:
    [optionally check the protocol length ar$pln]
    Merge_flag := false
    If the pair <protocol type, sender protocol address> is
        already in my translation table, update the sender
        hardware address field of the entry with the new
        information in the packet and set Merge_flag to true.
    ?Am I the target protocol address?
    Yes:
      If Merge_flag is false, add the triplet <protocol type,
          sender protocol address, sender hardware address> to
          the translation table.
      ?Is the opcode ares_op$REQUEST?  (NOW look at the opcode!!)
      Yes:
        Swap hardware and protocol fields, putting the local
            hardware and protocol addresses in the sender fields.
        Set the ar$op field to ares_op$REPLY
        Send the packet to the (new) target hardware address on
            the same hardware on which the request was received.
-/

/-- A station as reception sees it. -/
structure Station where
  /-- The hardware type it has ("Do I have the hardware type in ar$hrd?"). -/
  hrd : Nat
  /-- Its own hardware address. -/
  hw : Bytes
  /-- The protocols it speaks, each with its own address in that protocol
  ("Do I speak the protocol in ar$pro?", "Am I the target protocol
  address?"). -/
  addrs : List (Nat × Bytes)

/-- A translation table entry: <protocol type, sender protocol address,
sender hardware address>. -/
structure Entry where
  pro : Nat
  spa : Bytes
  sha : Bytes
deriving DecidableEq, Repr

abbrev Table := List Entry

/-- The steps RFC 826 leaves to the receiver: the checks "[optionally check
the hardware length ar$hln]" and "[optionally check the protocol length
ar$pln]", and whether to add the triplet of a sender not yet in the table
when the station is the target (`adds`). A receiver chooses each.

The add is the RFC's optimization, not its requirement: the algorithm is
one "similar to the following" (RFC 826, Packet Reception), and the add
rests on an assumption the RFC names. A station that declines it asks for
the sender when it has reason to talk to it; one that asked must add the
answer, or resolution never completes (`Station` in the link's reading
lets a station decline only for a sender it never asked for). The merge
stays: an entry already in the table takes the new hardware address, since
the RFC has the new address supersede the old one, so a station that keeps
an old address against a newer one (Linux's `locktime`) is outside the
algorithm.

RFC 826, Packet Reception, verbatim:

    Notice that the <protocol type, sender protocol address, sender
    hardware address> triplet is merged into the table before the
    opcode is looked at.  This is on the assumption that communcation
    is bidirectional; if A has some reason to talk to B, then B will
    probably have some reason to talk to A.  Notice also that if an
    entry already exists for the <protocol type, sender protocol
    address> pair, then the new hardware address supersedes the old
    one. -/
structure OptionalChecks where
  hln : Bool
  pln : Bool
  adds : Bool

/-- A reply the station sends, with the hardware address it goes to. -/
structure Reply where
  /-- "Send the packet to the (new) target hardware address on the same
  hardware on which the request was received." -/
  toHw : Bytes
  packet : Packet
deriving DecidableEq, Repr

/-- The reception algorithm ("Packet Reception"), with the optional checks
chosen. Every negative answer ends processing and discards the packet.
The reply is the request with the fields swapped, as the RFC says. If a
receiver skipped the ar$hln check and ar$hln differs from its own address
length, the swapped packet's hardware addresses differ in length, so no
octets satisfy `Link.Arp.Encodes` for it: the reply cannot be sent. -/
def receive (st : Station) (chk : OptionalChecks) (tbl : Table) (p : Packet) :
    Table × Option Reply :=
  -- ?Do I have the hardware type in ar$hrd?
  if p.hrd ≠ st.hrd then (tbl, none) else
  -- [optionally check the hardware length ar$hln]
  if chk.hln ∧ p.sha.length ≠ st.hw.length then (tbl, none) else
  -- ?Do I speak the protocol in ar$pro?
  match st.addrs.find? (·.1 == p.pro) with
  | none => (tbl, none)
  | some (_, myAddr) =>
    -- [optionally check the protocol length ar$pln]
    if chk.pln ∧ p.spa.length ≠ myAddr.length then (tbl, none) else
    -- If <protocol type, sender protocol address> is already in the table,
    -- update the sender hardware address and set Merge_flag.
    let merge := tbl.any fun e => e.pro == p.pro && e.spa == p.spa
    let tbl1 := tbl.map fun e =>
      if e.pro == p.pro && e.spa == p.spa then { e with sha := p.sha } else e
    -- ?Am I the target protocol address?
    if ¬ st.addrs.contains (p.pro, p.tpa) then (tbl1, none) else
    -- If Merge_flag is false, add the triplet (unless the receiver declines
    -- the add, `OptionalChecks.adds`).
    let tbl2 := if merge || !chk.adds then tbl1 else tbl1 ++ [⟨p.pro, p.spa, p.sha⟩]
    -- ?Is the opcode ares_op$REQUEST? (NOW look at the opcode!!)
    if p.op ≠ opRequest then (tbl2, none) else
    -- Swap hardware and protocol fields, putting the local hardware and
    -- protocol addresses in the sender fields; set ar$op to REPLY.
    (tbl2, some { toHw := p.sha,
                  packet := { p with op := opReply,
                                     sha := st.hw, spa := p.tpa,
                                     tha := p.sha, tpa := p.spa } })

/-- What a receiver may do with a packet: the algorithm under either choice
of each optional check. -/
def Receives (st : Station) (tbl : Table) (p : Packet) (tbl' : Table)
    (out : Option Reply) : Prop :=
  ∃ chk, receive st chk tbl p = (tbl', out)

/-- The requests a station may generate to resolve `target` in protocol
`pro` ("Packet Generation"): ar$hrd its hardware type, ar$pro the protocol,
ar$hln its hardware address length, ar$pln the protocol address length,
ar$op REQUEST, ar$sha and ar$spa its own addresses, ar$tpa the target.
"It does not set ar$tha to anything in particular", so any value of the
right length is allowed (the broadcast address among them). -/
def IsRequest (st : Station) (pro : Nat) (target : Bytes) (p : Packet) : Prop :=
  ∃ myAddr, (pro, myAddr) ∈ st.addrs ∧ target.length = myAddr.length
  ∧ p.hrd = st.hrd ∧ p.pro = pro ∧ p.op = opRequest
  ∧ p.sha = st.hw ∧ p.spa = myAddr ∧ p.tha.length = st.hw.length ∧ p.tpa = target

/-- Address resolution either returns an existing mapping or generates a
request on a cache miss (RFC 826, Packet Generation). This connects the
request fields to the actual translation table, instead of permitting an
unconditional request regardless of whether resolution is already known. -/
def Resolves (st : Station) (tbl : Table) (pro : Nat) (target : Bytes)
    (result : Sum Bytes Packet) : Prop :=
  match result with
  | .inl hw => ∃ e ∈ tbl, e.pro = pro ∧ e.spa = target ∧ e.sha = hw
  | .inr p => (¬ ∃ e ∈ tbl, e.pro = pro ∧ e.spa = target)
      ∧ IsRequest st pro target p ∧ WellFormed p

/-- Complete Ethernet request emission for a cache miss (RFC 826, Packet
Generation and Generalization). The station is Ethernet hardware, the
request is well formed, its destination is broadcast, and the frame
contains exactly that request plus permitted Ethernet padding. -/
def EthRequestEncodes (st : Station) (tbl : Table) (pro : Nat) (target : Bytes)
    (p : Packet) (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  st.hrd = hrdEthernet ∧ Resolves st tbl pro target (.inr p)
  ∧ EthFrameFor st.hw p none r ∧ Link.Eth.Encodes r wire

/-
RFC 1122, verbatim:

            2.3.2.1  ARP Cache Validation

                 (2)  Unicast Poll -- Actively poll the remote host by
                      periodically sending a point-to-point ARP Request
                      to it, and delete the entry if no ARP Reply is
                      received from N successive polls.  Again, the
                      timeout should be on the order of a minute, and
                      typically N is 2.
-/
/-- A unicast poll (RFC 1122 section 2.3.2.1, mechanism (2)): a request for
`target`, whose pair the table holds, sent point to point to the hardware
address the table holds for it. The request's fields are those of Packet
Generation (`IsRequest`), and the frame is the station's untagged ARP frame
(`EthFrameFor`). -/
def EthPollEncodes (st : Station) (tbl : Table) (pro : Nat) (target : Bytes)
    (p : Packet) (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  st.hrd = hrdEthernet ∧ IsRequest st pro target p ∧ WellFormed p
  ∧ (∃ e ∈ tbl, e.pro = pro ∧ e.spa = target ∧ EthFrameFor st.hw p (some e.sha) r)
  ∧ Link.Eth.Encodes r wire

/-- Complete Ethernet reply emission, tied to the received packet and
the actual reception step (RFC 826, Packet Reception). A skipped optional
length check cannot make an unencodable reply count as a wire reply. -/
def EthReplyEncodes (st : Station) (chk : OptionalChecks) (tbl tbl' : Table)
    (request : Packet) (reply : Reply) (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  st.hrd = hrdEthernet ∧ WellFormed request
  ∧ receive st chk tbl request = (tbl', some reply)
  ∧ WellFormed reply.packet
  ∧ EthFrameFor st.hw reply.packet (some reply.toHw) r ∧ Link.Eth.Encodes r wire

end Arp

/-! ## Address recognition (IEEE 802.3 clauses 4.2.4.1.1 and 4.2.9)

Which received frames are the station's. IEEE Std 802.3-2012 clause
4.2.4.1.1, verbatim:

   4.2.4.1.1 Address recognition

   The CSMA/CD MAC sublayer is capable of recognizing individual and group addresses.

      a)    Individual Addresses. The CSMA/CD MAC sublayer recognizes and accepts any frame whose DA
            field contains the individual address of the station.
      b)    Group Addresses. The CSMA/CD MAC sublayer recognizes and accepts any frame whose DA field
            contains the Broadcast address.

   The CSMA/CD MAC sublayer is capable of activating some number of group addresses as specified by
   higher layers. The CSMA/CD MAC sublayer recognizes and accepts any frame whose Destination Address
   field contains an active group address. An active group address may be deactivated.

   The MAC sublayer may also provide the capability of operating in the promiscuous receive mode. In this
   mode of operation, the MAC sublayer recognizes and accepts all valid frames, regardless of their
   Destination Address field values.

IEEE Std 802.3-2012 clause 4.2.9 (Frame reception), verbatim: the frame is
disassembled and passed on only when its destination is recognized,

   receiveSucceeding := LayerMgmtRecognizeAddress(destinationField);
   if receiveSucceeding then
       begin {Disassemble MAC frame}

and the function says what is recognized:

   function LayerMgmtRecognizeAddress(address: AddressValue): Boolean;
   begin
      if {promiscuous receive enabled} then LayerMgmtRecognizeAddress := true;
      if address = ... {MAC station address} then LayerMgmtRecognizeAddress := true;
      if address = ... {Broadcast address} then LayerMgmtRecognizeAddress := true;
      if address = ... {One of the addresses on the multicast list and multicast reception is enabled} then
                                                  LayerMgmtRecognizeAddress := true;
      LayerMgmtRecognizeAddress := false
   end; {LayerMgmtRecognizeAddress}
-/

namespace Eth

/-- What a station's MAC recognizes (IEEE 802.3 clause 4.2.4.1.1): its
individual address, the group addresses higher layers have activated (the
multicast list while multicast reception is enabled), and whether it
operates in the promiscuous receive mode the MAC "may also provide". -/
structure Recognition where
  /-- "the individual address of the station". -/
  station : Mac
  /-- An individual address: its I/G bit is clear (clause 3.2.3 b)). -/
  station_individual : isGroup station = false
  /-- The active group addresses: higher layers activate them, and one "may
  be deactivated". A module that cannot filter may accept more.

  RFC text (verbatim):
  RFC 1112 7.3:
     Any local network module is
     free to ignore LeaveLocalGroup requests, and may deliver up packets
     destined to more addresses than just those specified in
     JoinLocalGroup requests, if it is unable to filter incoming packets
     adequately.
  -/
  active : Mac → Bool
  /-- Each is a group address (clause 3.2.3 b)). -/
  active_group : ∀ m, active m = true → isGroup m = true
  /-- Whether promiscuous receive mode is enabled. -/
  promiscuous : Bool

/-- IEEE 802.3 clause 4.2.4.1.1: the MAC recognizes and accepts a frame
whose destination address is `dst`. -/
def Recognition.Recognizes (r : Recognition) (dst : Mac) : Prop :=
  r.promiscuous = true ∨ dst = r.station ∨ dst = broadcast ∨ r.active dst = true

instance (r : Recognition) (dst : Mac) : Decidable (r.Recognizes dst) := by
  unfold Recognition.Recognizes
  infer_instance

/-- a) The station's individual address is recognized. -/
theorem Recognition.recognizes_station (r : Recognition) : r.Recognizes r.station :=
  .inr (.inl rfl)

/-- b) The broadcast address is recognized. -/
theorem Recognition.recognizes_broadcast (r : Recognition) : r.Recognizes broadcast :=
  .inr (.inr (.inl rfl))

/-- An active group address is recognized. -/
theorem Recognition.recognizes_active (r : Recognition) {m : Mac} (h : r.active m = true) :
    r.Recognizes m :=
  .inr (.inr (.inr h))

/-- In promiscuous receive mode every frame is recognized. -/
theorem Recognition.recognizes_promiscuous (r : Recognition) (h : r.promiscuous = true)
    (dst : Mac) : r.Recognizes dst :=
  .inl h

/-- Out of promiscuous mode, nothing else is: not another station's
individual address, nor a group address that is not active. -/
theorem Recognition.not_recognizes (r : Recognition) {dst : Mac} (hp : r.promiscuous = false)
    (hs : dst ≠ r.station) (hb : dst ≠ broadcast) (ha : r.active dst = false) :
    ¬ r.Recognizes dst := by
  rintro (h | h | h | h)
  · rw [hp] at h; exact Bool.noConfusion h
  · exact hs h
  · exact hb h
  · rw [ha] at h; exact Bool.noConfusion h

theorem isGroup_broadcast : isGroup broadcast = true := by decide

/-- Out of promiscuous mode, the one individual address recognized is the
station's own. -/
theorem Recognition.recognizes_individual (r : Recognition) {dst : Mac}
    (hp : r.promiscuous = false) (hi : isGroup dst = false) :
    r.Recognizes dst ↔ dst = r.station := by
  constructor
  · rintro (h | h | h | h)
    · rw [hp] at h; exact Bool.noConfusion h
    · exact h
    · subst h; rw [isGroup_broadcast] at hi; exact Bool.noConfusion hi
    · rw [r.active_group dst h] at hi; exact Bool.noConfusion hi
  · rintro rfl; exact r.recognizes_station

end Eth

/-! ## What the link hands IP (RFC 1122 2.3.3, 2.4; RFC 894; RFC 2464)

What crosses from the link to IP is the shared boundary record
`StackBoundary.IpInput`: the octets for IP and how the frame was addressed.

RFC 1122 section 2.4, verbatim:

      The packet receive interface between the IP layer and the link
      layer MUST include a flag to indicate whether the incoming packet
      was addressed to a link-layer broadcast address.

RFC 1122 section 2.3.3, verbatim:

         Every Internet host connected to a 10Mbps Ethernet cable:

         o    MUST be able to send and receive packets using RFC-894
              encapsulation;

         o    SHOULD be able to receive RFC-1042 packets, intermixed
              with RFC-894 packets; and

RFC 894, Frame Format, verbatim:

   IP datagrams are transmitted in standard Ethernet frames.  The type
   field of the Ethernet frame must contain the value hexadecimal 0800.
   The data field contains the IP header followed immediately by the IP
   data.

   The minimum length of the data field of a packet sent over an
   Ethernet is 46 octets.  If necessary, the data field should be padded
   (with octets of zero) to meet the Ethernet minimum frame size.  This
   padding is not part of the IP packet and is not included in the total
   length field of the IP header.

RFC 2464 section 3, verbatim:

   IPv6 packets are transmitted in standard Ethernet frames.  The
   Ethernet header contains the Destination and Source Ethernet
   addresses and the Ethernet type code, which must contain the value
   86DD hexadecimal.  The data field contains the IPv6 header followed
   immediately by the payload, and possibly padding octets to meet the
   minimum frame size for the Ethernet link.
-/

namespace Eth

/-- How a received frame was addressed, the flag RFC 1122 section 2.4 puts
in the receive interface to IP: to the broadcast address (all ones, `broadcast`),
to another group address (`isGroup`), or to an individual address. -/
def cast (dst : Mac) : StackBoundary.LinkCast :=
  if dst = broadcast then .broadcast
  else if isGroup dst then .multicast
  else .unicast

/-- What the link hands IP for a frame the station recognizes, when it hands
IP anything. A type frame of type 0800 carries an IPv4 datagram and one of
type 86DD an IPv6 packet (RFC 894; RFC 2464 section 3); IP gets the frame's
data whole, pad included, since the pad "is not part of the IP packet and is
not included in the total length field of the IP header" (RFC 894, Frame
Format) and only IP can
tell it apart (`Frame.client`). The IPv4 input carries the destination's
class; the IPv6 input whether it was addressed to a group address, broadcast
included (RFC 1122 section 2.4; RFC 4443 2.4 (e.4), (e.5) treat link
multicast and link broadcast alike). An RFC 1042 packet holding an IPv4
datagram (`snapClient`) is one a host "SHOULD be able to receive" (RFC 1122
section 2.3.3): it may go to IP, as the same input. Nothing else is an IP
packet, and nothing else goes to IP. -/
def HandsUpClient (f : Frame) (out : Option (StackBoundary.IpInput Bytes)) : Prop :=
  match f.payload with
  | .typed etherType data =>
    if etherType = etherTypeIPv4 then out = some (.ipv4 data (cast f.dst))
    else if etherType = etherTypeIPv6 then out = some (.ipv6 data (isGroup f.dst))
    else out = none
  | .llc llc =>
    match snapClient llc with
    | some (etherType, data) =>
      if etherType = etherTypeIPv4 then out = some (.ipv4 data (cast f.dst)) ∨ out = none
      else out = none
    | none => out = none

/-- Whether the frame's data is an IPv4 datagram (RFC 894, or RFC 1042 as
`snapClient` reads it). -/
def carriesIpv4 (f : Frame) : Bool :=
  match f.payload with
  | .typed etherType _ => etherType == etherTypeIPv4
  | .llc llc =>
    match snapClient llc with
    | some (etherType, _) => etherType == etherTypeIPv4
    | none => false

/-
RFC 1112, verbatim:

7.3. Extensions to the Local Network Service Interface

   The local network module must not deliver up any multicast packets
   that were transmitted from that module; loopback of multicasts is
   handled at the IP layer or higher.
-/
/-- A multicast IPv4 packet this station transmitted: its frame comes from
the station's own address to a group address other than broadcast. RFC 1112
section 7.3 forbids delivering it up. -/
def OwnMulticast (r : Recognition) (f : Frame) : Prop :=
  f.src = r.station ∧ cast f.dst = .multicast ∧ carriesIpv4 f = true

instance (r : Recognition) (f : Frame) : Decidable (OwnMulticast r f) := by
  unfold OwnMulticast; infer_instance

/-- What the link hands IP for a received frame, at the station `r`: only a
frame `r` recognizes is the station's (IEEE 802.3 clauses 4.2.4.1.1 and
4.2.9, at `Recognition`), and it goes to IP as `HandsUpClient` says, unless
it is a multicast IPv4 packet the station sent (`OwnMulticast`, RFC 1112
section 7.3); any other goes nowhere. The station is one untagged
interface: an IPv4 frame's type field is 0800 (RFC 894, "The type field of
the Ethernet frame must contain the value hexadecimal 0800") and an IPv6
frame's 86DD (RFC 2464 section 3), and a tagged frame's type field is the
C-tag's 8100, so a tagged frame, on any VLAN, goes nowhere. Witnesses
`tagged_not_up` and `untagged_up`. -/
def HandsUp (r : Recognition) (f : Frame) (out : Option (StackBoundary.IpInput Bytes)) : Prop :=
  if r.Recognizes f.dst ∧ f.tag = none ∧ ¬ OwnMulticast r f then HandsUpClient f out else out = none

/-- A frame the station does not recognize goes nowhere. -/
theorem HandsUp.unrecognized {r : Recognition} {f : Frame}
    {out : Option (StackBoundary.IpInput Bytes)} (h : HandsUp r f out) (hn : ¬ r.Recognizes f.dst) :
    out = none := by
  unfold HandsUp at h
  simpa only [hn, false_and, ↓reduceIte] using h

/-- A tagged frame goes nowhere. -/
theorem HandsUp.tagged {r : Recognition} {f : Frame}
    {out : Option (StackBoundary.IpInput Bytes)} (h : HandsUp r f out) (ht : f.tag ≠ none) :
    out = none := by
  unfold HandsUp at h
  simpa only [ht, false_and, and_false, ↓reduceIte] using h

/-- Negative: an IPv4 frame to the station's own address on VLAN 42 does not
go to IP. -/
theorem tagged_not_up (r : Recognition) (src : Mac) (d : Bytes) (x : StackBoundary.IpInput Bytes) :
    ¬ HandsUp r ⟨r.station, src, some (tciOf 0 42), .typed etherTypeIPv4 d⟩ (some x) := by
  intro h
  exact absurd (h.tagged (by simp)) (by simp)

/-- Positive: the same frame untagged goes to IP whole, as unicast. -/
theorem untagged_up (r : Recognition) (src : Mac) (d : Bytes) :
    HandsUp r ⟨r.station, src, none, .typed etherTypeIPv4 d⟩ (some (.ipv4 d .unicast)) := by
  have hb : r.station ≠ broadcast := fun h => by
    have hi := r.station_individual
    rw [h] at hi
    exact absurd hi (by decide)
  have hc : cast r.station = .unicast := by simp [cast, hb, r.station_individual]
  unfold HandsUp
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨r.recognizes_station, rfl, fun ⟨_, h, _⟩ => by rw [hc] at h; cases h⟩)]
  simp [HandsUpClient, hc]

/-- A multicast IPv4 packet the station sent goes nowhere. -/
theorem HandsUp.own {r : Recognition} {f : Frame}
    {out : Option (StackBoundary.IpInput Bytes)} (h : HandsUp r f out) (ho : OwnMulticast r f) :
    out = none := by
  unfold HandsUp at h
  simpa only [ho, not_true_eq_false, and_false, ↓reduceIte] using h

/-- The allowed hand-ups with the SHOULD of RFC 1122 section 2.3.3: an
RFC 1042 packet holding an IPv4 datagram, in a frame the station
recognizes, goes to IP. -/
def HandsUpRecommended (r : Recognition) (f : Frame) (out : Option (StackBoundary.IpInput Bytes)) :
    Prop :=
  HandsUp r f out ∧
  ∀ llc data, r.Recognizes f.dst → f.tag = none → ¬ OwnMulticast r f → f.payload = .llc llc →
    snapClient llc = some (etherTypeIPv4, data) → out = some (.ipv4 data (cast f.dst))

/-- Every frame has exactly one recommended hand-up. -/
theorem handsUpRecommended_unique {r : Recognition} {f : Frame}
    {a b : Option (StackBoundary.IpInput Bytes)}
    (ha : HandsUpRecommended r f a) (hb : HandsUpRecommended r f b) : a = b := by
  obtain ⟨ha, ra⟩ := ha
  obtain ⟨hb, rb⟩ := hb
  unfold HandsUp at ha hb
  by_cases hr : r.Recognizes f.dst ∧ f.tag = none ∧ ¬ OwnMulticast r f
  swap
  · simp only [hr, ↓reduceIte] at ha hb; rw [ha, hb]
  simp only [hr] at ha hb
  obtain ⟨hr, htag, hno⟩ := hr
  unfold HandsUpClient at ha hb
  cases hp : f.payload with
  | typed etherType data =>
    rw [hp] at ha hb
    dsimp only at ha hb
    by_cases h4 : etherType = etherTypeIPv4
    · simp only [h4, ↓reduceIte] at ha hb; rw [ha, hb]
    · simp only [h4, ↓reduceIte] at ha hb
      by_cases h6 : etherType = etherTypeIPv6
      · simp only [h6, ↓reduceIte] at ha hb; rw [ha, hb]
      · simp only [h6, ↓reduceIte] at ha hb; rw [ha, hb]
  | llc llc =>
    rw [hp] at ha hb
    dsimp only at ha hb
    cases hs : snapClient llc with
    | none => rw [hs] at ha hb; rw [ha, hb]
    | some client =>
      obtain ⟨etherType, data⟩ := client
      rw [hs] at ha hb
      dsimp only at ha hb
      by_cases h4 : etherType = etherTypeIPv4
      · subst h4
        rw [ra llc data hr htag hno hp hs, rb llc data hr htag hno hp hs]
      · simp only [h4, ↓reduceIte] at ha hb; rw [ha, hb]

/-! ## What the link does with what IP sends (RFC 826, RFC 894; RFC 1122 2.3.2, 2.4)

What crosses from IP to the link is the shared boundary record
`StackBoundary.Frame`: an IPv4 datagram, the next hop IP chose for it, and the
datagram's TOS.

RFC 1122 section 2.4, verbatim:

      The packet send interface between the IP and link layers MUST
      include the 5-bit TOS field (see Section 3.2.1.6).

RFC 1122 section 3.2.1.6, verbatim:

            The particular link-layer mappings of TOS contained in RFC-
            795 SHOULD NOT be implemented.

RFC 826, Packet Generation (quoted in full at `Arp`), verbatim:

   The Address Resolution module
   tries to find this pair in a table.  If it finds the pair, it
   gives the corresponding 48.bit Ethernet address back to the
   caller (hardware driver) which then transmits the packet.  If it
   does not, it probably informs the caller that it is throwing the
   packet away (on the assumption the packet will be retransmitted
   by a higher network layer), and generates an Ethernet packet with
   a type field of ether_type$ADDRESS_RESOLUTION.

RFC 894, Frame Format (quoted in full at `Ipv4Encodes`), verbatim:

   IP datagrams are transmitted in standard Ethernet frames.  The type
   field of the Ethernet frame must contain the value hexadecimal 0800.

RFC 894, Broadcast Address, verbatim:

      The broadcast Internet address (the address on that network with a
      host part of all binary ones) should be mapped to the broadcast
      Ethernet address (of all binary ones, FF-FF-FF-FF-FF-FF hex).

RFC 1112 section 6.4, verbatim:

   The Ethernet directly supports the sending of local multicast packets
   by allowing multicast addresses in the destination field of Ethernet
   packets.  All that is needed to support the sending of multicast IP
   datagrams is a procedure for mapping IP host group addresses to
   Ethernet multicast addresses.

   An IP host group address is mapped to an Ethernet multicast address
   by placing the low-order 23-bits of the IP address into the low-order
   23 bits of the Ethernet multicast address 01-00-5E-00-00-00 (hex).
   Because there are 28 significant bits in an IP host group address,
   more than one host group address may map to the same Ethernet
   multicast address.

RFC 1122 section 2.3.3, verbatim:

            o    MUST be able to send and receive packets using RFC-894
                 encapsulation;

RFC 1122 section 2.3.2.2, verbatim:

            The link layer SHOULD save (rather than discard) at least
            one (the latest) packet of each set of packets destined to
            the same unresolved IP address, and transmit the saved
            packet when the address has been resolved.

RFC 1122 section 2.4, verbatim:

      The link layer MUST NOT report a Destination Unreachable error to
      IP solely because there is no ARP cache entry for a destination.
-/

/-- What the link does with an IPv4 datagram IP gives it: send it in a
frame (`frame`), or, with no translation for the next hop, send the ARP
request for it (`request`); the datagram then is not sent ("it probably
informs the caller that it is throwing the packet away"). Neither is a
report to IP (RFC 1122 2.4). -/
inductive Ipv4Sent where
  | frame (wire : Bytes)
  | request (wire : Bytes)
deriving DecidableEq, Repr

/-
RFC 894, Address Mappings, verbatim:

   Broadcast Address

      The broadcast Internet address (the address on that network with a
      host part of all binary ones) should be mapped to the broadcast
      Ethernet address (of all binary ones, FF-FF-FF-FF-FF-FF hex).

RFC 1112 section 6.4, verbatim:

   An IP host group address is mapped to an Ethernet multicast address
   by placing the low-order 23-bits of the IP address into the low-order
   23 bits of the Ethernet multicast address 01-00-5E-00-00-00 (hex).
-/

/-- The outcomes RFC 826 and RFC 894 allow an Ethernet station for the frame
`f` IP sends: the IPv4 datagram `f.bytes` to the next hop `f.nextHop`, with
its TOS `f.tos`. The TOS is taken, as RFC 1122 section 2.4 requires of the
interface, and changes nothing on Ethernet: RFC 894 frames have no field for
it, and RFC 1122 section 3.2.1.6 says RFC 795's link-layer mappings of TOS
"SHOULD NOT be implemented" (RFC 1122 section 3.2.1.6).
* A frame: an RFC 894 frame of the datagram (`Ipv4Encodes`, type 0800, zero
  pad), from the station's own address, to the Ethernet address the
  translation table gives the pair <0800, next hop> ("If it finds the pair, it
  gives the corresponding 48.bit Ethernet address back to the caller (hardware
  driver) which then transmits the packet", RFC 826, Packet Generation), or,
  for a broadcast IP address (`isBroadcast`, defaulting to the limited
  broadcast address 255.255.255.255, whose host part is all ones under any
  mask, and allowing subnet-directed broadcasts when parameterized), to the
  broadcast Ethernet address (RFC 894: "should be mapped"), or, for an IP host
  group address (class D: its first four bits 1110), to the Ethernet multicast
  address 01-00-5E-00-00-00 with the low-order 23 bits of the IP address in its
  low-order 23 bits (RFC 1112 section 6.4).
* A request: the next hop is neither broadcast nor an IP host group
  (which map directly without ARP), the pair is not in the table, and the
  station broadcasts the ARP request for it (`Arp.EthRequestEncodes`). -/
def SendsIpv4 (st : Arp.Station) (tbl : Arp.Table) (f : StackBoundary.Frame) (out : Ipv4Sent)
    (isBroadcast : Bytes → Prop := fun p => p = [255, 255, 255, 255]) : Prop :=
  match out with
  | .frame wire => st.hrd = Arp.hrdEthernet ∧ ∃ dst src : Mac, src.toList = st.hw ∧
      (Arp.Resolves st tbl etherTypeIPv4 f.nextHop (.inl dst.toList) ∨
        (isBroadcast f.nextHop ∧ dst = broadcast) ∨
        (∃ a b c d : UInt8, f.nextHop = [a, b, c, d] ∧ a.toNat / 16 = 14 ∧
          dst = #v[0x01, 0x00, 0x5E, b % 128, c, d])) ∧
      Ipv4Encodes dst src none f.bytes wire
  | .request wire => ¬ isBroadcast f.nextHop ∧
      ¬ (∃ a b c d : UInt8, f.nextHop = [a, b, c, d] ∧ a.toNat / 16 = 14) ∧
      ∃ p r, Arp.EthRequestEncodes st tbl etherTypeIPv4 f.nextHop p r wire

end Eth

/-! ## RFC 4861 reception effects on on-link and routing state -/

namespace Nd

/-
RFC 4861 section 4.6.2, verbatim:

      L              1-bit on-link flag.  When set, indicates that this
                     prefix can be used for on-link determination.  When
                     not set the advertisement makes no statement about
                     on-link or off-link properties of the prefix.  In
                     other words, if the L flag is not set a host MUST
                     NOT conclude that an address derived from the
                     prefix is off-link.  That is, it MUST NOT update a
                     previous indication that the address is on-link.

RFC 4861 section 6.3.4, verbatim:

   For each Prefix Information option with the on-link flag set, a host
   does the following:

      - If the prefix is the link-local prefix, silently ignore the
        Prefix Information option.

      - If the prefix is not already present in the Prefix List, and the
        Prefix Information option's Valid Lifetime field is non-zero,
        create a new entry for the prefix and initialize its
        invalidation timer to the Valid Lifetime value in the Prefix
        Information option.

      - If the prefix is already present in the host's Prefix List as
        the result of a previously received advertisement, reset its
        invalidation timer to the Valid Lifetime value in the Prefix
        Information option.  If the new Lifetime value is zero, time-out
        the prefix immediately (see Section 6.3.5).

      - If the Prefix Information option's Valid Lifetime field is zero,
        and the prefix is not present in the host's Prefix List,
        silently ignore the option.

RFC 4861 section 8.2, verbatim:

   A router MUST NOT update its routing tables upon receipt of a
   Redirect.

RFC 4861 section 9, verbatim:

   In order to ensure that future extensions properly coexist with
   current implementations, all nodes MUST silently ignore any options
   they do not recognize in received ND packets and continue processing
   the packet.  All options specified in this document MUST be
   recognized.  A node MUST NOT ignore valid options just because the ND
   message contains unrecognized ones.

   The current set of options is defined in such a way that receivers
   can process multiple options in the same packet independently of each
   other.
-/

/-- The change a Prefix Information option makes to the remaining on-link
lifetime of this exact prefix (RFC 4861 sections 4.6.2 and 6.3.4). An L-clear
option leaves prior knowledge unchanged; it is not an off-link assertion.
An L-set option for a non-link-local prefix installs or refreshes its
lifetime, or removes that prefix when the advertised lifetime is zero.
Address autoconfiguration uses A independently and is not this operation. -/
def onLinkUpdate (p : PrefixInfo) (before : Option Lifetime) : Option Lifetime :=
  if !p.onLink || p.isLinkLocal then before
  else if p.validLifetime = .seconds 0 then none
  else some p.validLifetime

/-- Apply received options to one exact prefix's on-link lifetime
(RFC 4861 sections 4.6.2, 6.3.4 and 9). Absent, unknown and unrelated
options make no change. A receiver may process any permutation of the
options; each occurrence, including a duplicate, is processed independently. -/
def OnLinkEffects (options : List Option') (prefixAddr : Ip6) (len : Nat)
    (before after : Option Lifetime) : Prop :=
  ∃ order : List Option', order.Perm options ∧ after = order.foldl (fun current o =>
    match o with
    | .prefixInfo p =>
      if p.prefixLength = len ∧ p.prefixAddr = prefixAddr then onLinkUpdate p current else current
    | _ => current) before

/-- Reception with the routing-table effect made explicit. A router may
inspect or discard a Redirect, but its actual routing state must remain
unchanged (RFC 4861 section 8.2). The state representation is arbitrary;
the equality requirement is not. A host's routing changes are section
8.3's. -/
def ReceivesWithRoutes {RoutingState : Type} (rx : Link.Nd.Receiver) (ip : IpFields)
    (icmp : Bytes) (out : Link.Nd.Outcome) (before after : RoutingState) : Prop :=
  Link.Nd.Receives rx ip icmp out
  ∧ (rx.role = .router → Link.byteAt icmp 0 = Link.Nd.Kind.redirect.type → after = before)

/-- Reception's on-link effect for one prefix, including preservation when
an option is absent or L is clear (RFC 4861 sections 4.6.2, 6.3.4 and 9).
This describes option processing; independent timer expiry and storage-pressure
collection (RFC 4861 section 5.3) are not folded into this effect. -/
def ReceivesWithOnLink (rx : Link.Nd.Receiver) (ip : IpFields) (icmp : Bytes)
    (out : Link.Nd.Outcome) (prefixAddr : Ip6) (len : Nat) (before after : Option Lifetime) : Prop :=
  Link.Nd.Receives rx ip icmp out
  ∧ (rx.role = .host → match out with
    | .accept _ options => OnLinkEffects options prefixAddr len before after
    | _ => after = before)



/-- The unspecified address, all zeros (RFC 4291 section 2.5.2), the source of RS and NS under RFC 4861 sections 4.1 and 4.3. -/
def unspecified : Ip6 := Vector.replicate 16 0

/-- RFC 4861 section 5.2 on-link prefix matching. -/
def matchesPrefix (a p : Ip6) (len : Nat) : Bool := maskPrefix a len == maskPrefix p len

-- RFC 4861 section 4.6.2, verbatim:
--
-- 4.6.2.  Prefix Information
--
--        0                   1                   2                   3
--        0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |     Type      |    Length     | Prefix Length |L|A| Reserved1 |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                         Valid Lifetime                        |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                       Preferred Lifetime                      |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                           Reserved2                           |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +                            Prefix                             +
--       |                                                               |
--       +                                                               +
--       |                                                               |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--    Fields:
--
--       Type           3
--
--       Length         4
--
--       Prefix Length  8-bit unsigned integer.  The number of leading bits
--                      in the Prefix that are valid.  The value ranges
--                      from 0 to 128.  The prefix length field provides
--                      necessary information for on-link determination
--                      (when combined with the L flag in the prefix
--                      information option).  It also assists with address
--                      autoconfiguration as specified in [ADDRCONF], for
--                      which there may be more restrictions on the prefix
--                      length.
--
--       L              1-bit on-link flag.  When set, indicates that this
--                      prefix can be used for on-link determination.  When
--                      not set the advertisement makes no statement about
--                      on-link or off-link properties of the prefix.  In
--                      other words, if the L flag is not set a host MUST
--                      NOT conclude that an address derived from the
--                      prefix is off-link.  That is, it MUST NOT update a
--                      previous indication that the address is on-link.
--
--       A              1-bit autonomous address-configuration flag.  When
--                      set indicates that this prefix can be used for
--                      stateless address configuration as specified in
--                      [ADDRCONF].
--
--       Reserved1      6-bit unused field.  It MUST be initialized to zero
--                      by the sender and MUST be ignored by the receiver.
--
--       Valid Lifetime
--                      32-bit unsigned integer.  The length of time in
--                      seconds (relative to the time the packet is sent)
--                      that the prefix is valid for the purpose of on-link
--                      determination.  A value of all one bits
--                      (0xffffffff) represents infinity.  The Valid
--                      Lifetime is also used by [ADDRCONF].
--
--       Preferred Lifetime
--                      32-bit unsigned integer.  The length of time in
--                      seconds (relative to the time the packet is sent)
--                      that addresses generated from the prefix via
--                      stateless address autoconfiguration remain
--                      preferred [ADDRCONF].  A value of all one bits
--                      (0xffffffff) represents infinity.  See [ADDRCONF].
--
--                      Note that the value of this field MUST NOT exceed
--                      the Valid Lifetime field to avoid preferring
--                      addresses that are no longer valid.
--
--       Reserved2      This field is unused.  It MUST be initialized to
--                      zero by the sender and MUST be ignored by the
--                      receiver.
--
--       Prefix         An IP address or a prefix of an IP address.  The
--                      Prefix Length field contains the number of valid
--                      leading bits in the prefix.  The bits in the prefix
--                      after the prefix length are reserved and MUST be
--                      initialized to zero by the sender and ignored by
--                      the receiver.  A router SHOULD NOT send a prefix
--                      option for the link-local prefix and a host SHOULD
--                      ignore such a prefix option.
--
--    Description
--                      The Prefix Information option provide hosts with
--                      on-link prefixes and prefixes for Address
--                      Autoconfiguration.  The Prefix Information option
--                      appears in Router Advertisement packets and MUST be
--                      silently ignored for other messages.
--

-- RFC 4861 section 6.3.5, verbatim:
--
-- 6.3.5.  Timing out Prefixes and Default Routers
--
--    Whenever the invalidation timer expires for a Prefix List entry, that
--    entry is discarded.  No existing Destination Cache entries need be
--    updated, however.  Should a reachability problem arise with an
--    existing Neighbor Cache entry, Neighbor Unreachability Detection will
--    perform any needed recovery.
--
--    Whenever the Lifetime of an entry in the Default Router List expires,
--    that entry is discarded.  When removing a router from the Default
--    Router list, the node MUST update the Destination Cache in such a way
--    that all entries using the router perform next-hop determination
--    again rather than continue sending traffic to the (deleted) router.
--


/-- RFC 4861 section 4.6.2 expiry, with none meaning infinity. -/
abbrev Expiry := Option Nat

/-- RFC 4861 sections 4.6.2 and 6.3.5 seconds converted to absolute milliseconds. -/
def expiration (now : Nat) : Lifetime → Expiry
  | .seconds n => some (now + 1000 * n)
  | .infinity => none

/-- RFC 4861 section 6.3.5 expiry includes the deadline itself. -/
def alive (now : Nat) : Expiry → Bool
  | none => true
  | some deadline => now < deadline

/-- RFC 4862 section 5.5.3 remaining lifetime in milliseconds, infinity preserved. -/
def remaining (now : Nat) : Expiry → Option Nat
  | none => none
  | some deadline => some (deadline - now)


/-
RFC 4862 section 5.5.3, verbatim:

    c)  If the preferred lifetime is greater than the valid lifetime,
      silently ignore the Prefix Information option.  A node MAY wish to
      log a system management error in this case.

    e)  If the advertised prefix is equal to the prefix of an address
      configured by stateless autoconfiguration in the list, the
      preferred lifetime of the address is reset to the Preferred
      Lifetime in the received advertisement.  The specific action to
      perform for the valid lifetime of the address depends on the Valid
      Lifetime in the received advertisement and the remaining time to
      the valid lifetime expiration of the previously autoconfigured
      address.  We call the remaining time "RemainingLifetime" in the
      following discussion:

      1.  If the received Valid Lifetime is greater than 2 hours or
          greater than RemainingLifetime, set the valid lifetime of the
          corresponding address to the advertised Valid Lifetime.

      2.  If RemainingLifetime is less than or equal to 2 hours, ignore
          the Prefix Information option with regards to the valid
          lifetime, unless the Router Advertisement from which this
          option was obtained has been authenticated (e.g., via Secure
          Neighbor Discovery [RFC3971]).  If the Router Advertisement
          was authenticated, the valid lifetime of the corresponding
          address should be set to the Valid Lifetime in the received
          option.

      3.  Otherwise, reset the valid lifetime of the corresponding
          address to 2 hours.
-/
/- `updatedValid` is rules 1 to 3 in milliseconds, with an infinite
lifetime as `none`, greater than every finite one. -/
/-- RFC 4862 section 5.5.3 lifetime comparison with infinity greater than finite. -/
def lifetimeLe : Lifetime → Lifetime → Bool
  | _, .infinity => true
  | .infinity, .seconds _ => false
  | .seconds a, .seconds b => a ≤ b

/-- RFC 4862 section 5.5.3 authenticated advertisements bypass the two-hour
floor only in the short-remaining-lifetime case stated by the RFC. -/
def updatedValid (now : Nat) (old : Expiry) (new : Lifetime) (authenticated : Bool) : Expiry :=
  match new with
  | .infinity => none
  | .seconds seconds =>
    let advertised := seconds * 1000
    match remaining now old with
    | none => if advertised > 7200000 then some (now + advertised) else some (now + 7200000)
    | some rem =>
      if advertised > 7200000 || advertised > rem then some (now + advertised)
      else if rem ≤ 7200000 then if authenticated then some (now + advertised) else old
      else some (now + 7200000)


/-
RFC 4861 section 5.2, verbatim:

   Next-hop determination for a given unicast destination operates as
   follows.  The sender performs a longest prefix match against the
   Prefix List to determine whether the packet's destination is on- or
   off-link.  If the destination is on-link, the next-hop address is the
   same as the packet's destination address.  Otherwise, the sender
   selects a router from the Default Router List (following the rules
   described in Section 6.3.6).

RFC 4861 section 7.2, verbatim:

   Address resolution is never
   performed on multicast addresses.
-/
/-- A next hop the link can resolve for this destination. "Address
resolution is never performed on multicast addresses" (RFC 4861 section
7.2), and the unspecified address is no neighbor's (RFC 4291 section
2.5.2), so a packet to a unicast destination needs a unicast next hop. A
multicast destination needs no resolution (RFC 2464 section 7). -/
def resolvableHop (destination hop : Ip6) : Bool :=
  isMulticast destination || !(isMulticast hop || hop == unspecified)

-- RFC 4861 section 11.2, verbatim:
--
-- 11.2.  Securing Neighbor Discovery Messages
--
--    The protocol reduces the exposure to the above threats in the absence
--    of authentication by ignoring ND packets received from off-link
--    senders.  The Hop Limit field of all received packets is verified to
--    contain 255, the maximum legal value.  Because routers decrement the
--    Hop Limit on all packets they forward, received packets containing a
--    Hop Limit of 255 must have originated from a neighbor.
--
--    Cryptographic security mechanisms for Neighbor Discovery are outside
--    the scope of this document and are defined in [SEND].  Alternatively,
--    IPsec can be used for IP layer authentication [IPv6-SA].  The use of
--    the Internet Key Exchange (IKE) is not suited for creating dynamic
--    security associations that can be used to secure address resolution
--    or neighbor solicitation messages as documented in [ICMPIKE].
--
--    In some cases, it may be acceptable to use statically configured
--    security associations with either [IPv6-AUTH] or [IPv6-ESP] to secure
--    Neighbor Discovery messages.  However, it is important to note that
--    statically configured security associations are not scalable
--    (especially when considering multicast links) and are therefore
--    limited to small networks with known hosts.  In any case, if either
--    [IPv6-AUTH] or [IPv6-ESP] is used, ND packets MUST be verified for
--    the purpose of authentication.  Packets that fail authentication
--    checks MUST be silently discarded.
--

-- RFC 8200 section 4, verbatim:
--
-- 4.  IPv6 Extension Headers
--
--    In IPv6, optional internet-layer information is encoded in separate
--    headers that may be placed between the IPv6 header and the upper-
--    layer header in a packet.  There is a small number of such extension
--    headers, each one identified by a distinct Next Header value.
--
--    Extension headers are numbered from IANA IP Protocol Numbers
--    [IANA-PN], the same values used for IPv4 and IPv6.  When processing a
--    sequence of Next Header values in a packet, the first one that is not
--    an extension header [IANA-EH] indicates that the next item in the
--    packet is the corresponding upper-layer header.  A special "No Next
--    Header" value is used if there is no upper-layer header.
--
--    As illustrated in these examples, an IPv6 packet may carry zero, one,
--    or more extension headers, each identified by the Next Header field
--    of the preceding header:
--
--    +---------------+------------------------
--    |  IPv6 header  | TCP header + data
--    |               |
--    | Next Header = |
--    |      TCP      |
--    +---------------+------------------------
--
--    +---------------+----------------+------------------------
--    |  IPv6 header  | Routing header | TCP header + data
--    |               |                |
--    | Next Header = |  Next Header = |
--    |    Routing    |      TCP       |
--    +---------------+----------------+------------------------
--
--    +---------------+----------------+-----------------+-----------------
--    |  IPv6 header  | Routing header | Fragment header | fragment of TCP
--    |               |                |                 |  header + data
--    | Next Header = |  Next Header = |  Next Header =  |

-- RFC 4302 section 3.4.4, verbatim:
--
-- 3.4.4.  Integrity Check Value Verification
--
--    The receiver computes the ICV over the appropriate fields of the
--    packet, using the specified integrity algorithm, and verifies that it
--    is the same as the ICV included in the ICV field of the packet.
--    Details of the computation are provided below.
--
--    If the computed and received ICVs match, then the datagram is valid,
--    and it is accepted.  If the test fails, then the receiver MUST
--    discard the received IP datagram as invalid.  This is an auditable
--    event.  The audit log entry SHOULD include the SPI value, date/time
--    received, Source Address, Destination Address, and (in IPv6) the Flow
--    ID.
--
--    Implementation Note:
--
--       Implementations can use any set of steps that results in the same
--       result as the following set of steps.  Begin by saving the ICV
--       value and replacing it (but not any ICV field padding) with zero.
--       Zero all other fields that may have been modified during transit.
--       (See Section 3.3.3.1, "Handling Mutable Fields", for a discussion
--       of which fields are zeroed before performing the ICV calculation.)
--
--       If the ESN option is elected for this SA, append the high-order 32
--       bits of the ESN after the end of the packet.  Check the overall
--       length of the packet (as described above), and if it requires
--       implicit padding based on the requirements of the integrity
--       algorithm, append zero-filled bytes to the end of the packet
--       (after the ESN if present) as required.  Perform the ICV
--       computation and compare the result with the saved value, using the
--       comparison rules defined by the algorithm specification.  (For
--       example, if a digital signature and one-way hash are used for the
--       ICV computation, the matching process is more complex.)
--


/-- Authentication belongs to the actual Next Header chain, including
protection nested inside ESP (RFC 8200 section 4; RFC 4302 section 3.4;
RFC 4303 section 3.4). A provider's answer for an unrelated suffix cannot
authenticate an advertisement (RFC 4862 section 5.5.3). -/
inductive Opened {layer : Ipv6Layer} {packet icmp : Bytes} {sending : Bool} :
    {first : Bool} → {next : Nat} → {wire headers : Bytes} → {extra : Nat} →
    {route : Option Ip6} →
    Link.Nd.ExtensionChain layer packet icmp sending first next wire headers extra route → Prop where
  | security (chain : Link.Nd.ExtensionChain layer packet icmp sending
      first next wire headers extra route) (securityHeader : next = 50 ∨ next = 51) : Opened chain
  | options (first kind h rest headers extra route kindOk hopFirst size rcvSkip)
      (tail : Link.Nd.ExtensionChain layer packet icmp sending false
        (Link.byteAt h 0) rest headers extra route) (opened : Opened tail) :
      Opened (.options first kind h rest headers extra route kindOk hopFirst size rcvSkip tail)
  | routing (first h rest headers extra route here size rcvZero destination)
      (tail : Link.Nd.ExtensionChain layer packet icmp sending false
        (Link.byteAt h 0) rest headers extra route) (opened : Opened tail) :
      Opened (.routing first h rest headers extra route here size rcvZero destination tail)

/-- Plain ICMPv6 is unauthenticated regardless of what the provider would
return if called on bytes outside the actual Next Header chain. -/
theorem Opened.next_ne_upper {layer : Ipv6Layer} {packet icmp : Bytes} {sending first : Bool}
    {next : Nat} {wire headers : Bytes} {extra : Nat} {route : Option Ip6}
    {chain : Link.Nd.ExtensionChain layer packet icmp sending first next wire headers extra route}
    (opened : Opened chain) : next ≠ 58 := by
  cases opened with
  | security _ securityHeader => omega
  | options _ _ _ _ _ _ _ kindOk _ _ _ _ => rcases kindOk with h | h <;> omega
  | routing => decide

theorem Opened.not_upper {layer : Ipv6Layer} {packet icmp : Bytes} {sending first : Bool} :
    ¬ Opened (Link.Nd.ExtensionChain.upper (layer := layer) (packet := packet)
      (icmp := icmp) (sending := sending) first) := by
  intro h
  exact h.next_ne_upper rfl

namespace AuthenticationExamples

/-- The former suffix test accepts an unrelated successful provider call
on an unprotected packet. RFC 8200 section 4 follows Next Header instead. -/
def unrelatedProvider : Ipv6Layer where
  openSecurity := fun _ _ _ => some (58, [])

example : ∃ proto suffix result, (proto = 50 ∨ proto = 51) ∧ suffix <:+ ([58] : Bytes)
    ∧ unrelatedProvider.openSecurity [58] proto suffix = some result := by
  exact ⟨50, [], (58, []), Or.inl rfl, List.nil_suffix, rfl⟩

example : ¬ Opened (Link.Nd.ExtensionChain.upper (layer := unrelatedProvider)
    (packet := [58]) (icmp := [58]) (sending := false) true) := Opened.not_upper

/-- AH is accepted only with the actual authenticated header and suffix
(RFC 4302 sections 2.2 and 3.4). -/
def ahHeader : Bytes := [58, 2] ++ List.replicate 14 0

def ahProvider : Ipv6Layer where
  openSecurity := fun _ next wire =>
    if next = 51 ∧ wire = ahHeader then some (58, []) else none

theorem ahTail (packet : Bytes) (first : Bool) :
    Link.Nd.ExtensionChain ahProvider packet [] false first 51 ahHeader
    ahHeader 0 none :=
  .authentication first ahHeader [] [] 0 none (by decide) (by decide) (by decide)
    (by simp) (by rfl) (.upper false)

theorem ahChain : Link.Nd.ExtensionChain ahProvider ahHeader [] false true 51 ahHeader
    ahHeader 0 none := ahTail ahHeader true

example : Opened ahChain := .security ahChain (Or.inr rfl)

/-- A failed verification cannot build the actual AH chain (RFC 4302
section 3.4.4); recognizing the Next Header number alone is insufficient. -/
example {packet icmp wire headers : Bytes} {sending first : Bool} {extra : Nat}
    {route : Option Ip6} :
    ¬ Link.Nd.ExtensionChain ({} : Ipv6Layer) packet icmp sending first 51
      wire headers extra route := by
  intro chain
  cases chain <;> simp_all

/-- ESP may contain another extension before ICMPv6. Authentication follows
the actual opened bytes, including nested protection (RFC 4303 section 3.4). -/
def espWire : Bytes := List.replicate 26 0

def nestedProvider : Ipv6Layer where
  openSecurity := fun _ next wire =>
    if next = 50 ∧ wire = espWire then some (51, ahHeader)
    else if next = 51 ∧ wire = ahHeader then some (58, []) else none

theorem nestedChain : Link.Nd.ExtensionChain nestedProvider espWire [] false true 50
    espWire ahHeader 10 none :=
  .esp true espWire ahHeader ahHeader 51 0 none (by decide) (by decide) (by decide)
    (.authentication false ahHeader [] [] 0 none (by decide) (by decide) (by decide)
      (by simp) (by decide) (.upper false))

example : Opened nestedChain := .security nestedChain (Or.inl rfl)

/-- A Destination Options header before AH must not hide its authentication
(RFC 8200 section 4.1). -/
def optionsHeader : Bytes := [51, 0, 0, 0, 0, 0, 0, 0]

theorem optionsChain : Link.Nd.ExtensionChain ahProvider (optionsHeader ++ ahHeader) []
    false true 60 (optionsHeader ++ ahHeader) (optionsHeader ++ ahHeader) 0 none :=
  .options true 60 optionsHeader ahHeader ahHeader 0 none (Or.inr rfl)
    (by decide) (by decide) (fun _ => Link.Nd.optionsSkip_replicate_zero 6)
    (ahTail (optionsHeader ++ ahHeader) false)

example : Opened optionsChain :=
  .options true 60 optionsHeader ahHeader ahHeader 0 none (Or.inr rfl)
    (by decide) (by decide) (fun _ => Link.Nd.optionsSkip_replicate_zero 6) (ahTail (optionsHeader ++ ahHeader) false)
    (.security _ (Or.inr rfl))

/-- Routing headers are traversed as well (RFC 8200 section 4.4). -/
theorem routingChain : Link.Nd.ExtensionChain ahProvider (optionsHeader ++ ahHeader) []
    false true 43 (optionsHeader ++ ahHeader) (optionsHeader ++ ahHeader) 0 none :=
  .routing true optionsHeader ahHeader ahHeader 0 none none (by decide) (fun _ => by decide)
    (by decide) (ahTail (optionsHeader ++ ahHeader) false)

example : Opened routingChain :=
  .routing true optionsHeader ahHeader ahHeader 0 none none (by decide) (fun _ => by decide)
    (by decide) (ahTail (optionsHeader ++ ahHeader) false) (.security _ (Or.inr rfl))

/-- Authentication changes only the short remaining lifetime branch of
RFC 4862 section 5.5.3 paragraph e. It never bypasses the other branches. -/
example : updatedValid 0 (some 3600000) (.seconds 0) true = some 0 ∧
    updatedValid 0 (some 3600000) (.seconds 0) false = some 3600000 ∧
    updatedValid 0 (some 10000000) (.seconds 0) true = some 7200000 ∧
    updatedValid 0 none (.seconds 0) true = some 7200000 := by decide

end AuthenticationExamples

#print axioms Opened.next_ne_upper
#print axioms AuthenticationExamples.ahChain
#print axioms AuthenticationExamples.nestedChain

/-- RFC 4862 section 5.4.5: "If the address is a link-local address formed
from an interface identifier based on the hardware address, which is
supposed to be uniquely assigned (e.g., EUI-64 for an Ethernet interface),
IP operation on the interface SHOULD be disabled. By disabling IP
operation, the node will then:
- not send any IP packets from the interface,
- silently drop any IP packets received on the interface, and
- not forward any IP packets to the interface (when acting as a router or
  processing a packet with a Routing header)."
IP is IPv6 ("as specified in Section 2, "IP" means "IPv6" in the above
description"). `sends` holds of the IPv6 packets the node sends from the
interface, `delivers` of what the link hands IP from the interface
(`StackBoundary.IpInput`, as `Eth.HandsUp` states it), and `forwards` of the
IPv6 packets it forwards to the interface. -/
structure IpDisabled (sends : Bytes → Prop) (delivers : StackBoundary.IpInput Bytes → Prop)
    (forwards : Bytes → Prop) : Prop where
  noSend : ∀ p, ¬ sends p
  noDelivery : ∀ p group, ¬ delivers (.ipv6 p group)
  noForward : ∀ p, ¬ forwards p

end Nd

end Link

#print axioms Link.Eth.tagged_not_up
#print axioms Link.Eth.untagged_up
