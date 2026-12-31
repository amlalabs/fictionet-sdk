import FictionetStack

/-! # What a frame says, by its octets

These read a frame as RFC 894, RFC 826, RFC 791, RFC 8200, RFC 4861 and RFC 9293 3.1 lay it out,
with no help from the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-! ## Addresses -/

def isV6 : addresses.Address → Bool
  | .V4 _ => false
  | .V6 _ => true

def valueOf : addresses.Address → Nat
  | .V4 octets => (core.num.U32.from_be_bytes octets).val
  | .V6 octets => (core.num.U128.from_be_bytes octets).val

/-- No router has it, so no packet can follow a route by it. For IPv4 a loopback address ("MUST NOT appear outside a host",
RFC 1122 3.2.1.3 (g); Linux takes such a route) or a group (nobody answers ARP for one).
Linux refuses the route in `fib_check_nh_v4_gw` with "Nexthop has invalid gateway". For IPv6 the unspecified address ("must never be assigned to any node",
RFC 4291 2.5.2), the loopback address (on "an imaginary link that goes nowhere", RFC 4291 2.5.3) or a group ("Address resolution is
never performed on multicast addresses", RFC 4861 7.2); Linux refuses all three (`ip6_validate_gw`). -/
def NotForRouters (a : addresses.Address) : Prop :=
  if isV6 a then valueOf a ≤ 1 ∨ valueOf a / 2 ^ 120 = 255 else valueOf a / 2 ^ 24 = 127 ∨ valueOf a / 2 ^ 28 = 14

def octetsOf : addresses.Address → List U8
  | .V4 a => a.val
  | .V6 a => a.val

/-- The ends of a connection: ours, then the peer's. -/
structure Flow where
  source : addresses.Address
  port : U16
  remote : addresses.Endpoint

/-! ## Octets -/

def octet (frame : List U8) (at_ : Nat) : Nat := ((frame[at_]?).map (·.val)).getD 0

theorem octet_drop (frame : List U8) (a i : Nat) : octet (frame.drop a) i = octet frame (a + i) := by
  unfold octet; rw [List.getElem?_drop]

/-- Two octets, and four, as a number. -/
def word (frame : List U8) (at_ : Nat) : Nat := octet frame at_ * 256 + octet frame (at_ + 1)

def long (frame : List U8) (at_ : Nat) : Nat := word frame at_ * 65536 + word frame (at_ + 2)

/-- The sum of the 16-bit words; an odd octet at the end is padded with zero. -/
def sum16 : List U8 → Nat
  | a :: b :: rest => a.val * 256 + b.val + sum16 rest
  | [a] => a.val * 256
  | [] => 0

/-! ## Frames -/

/-- The octets of the link header: Ethernet has two addresses and a type, bare IP has none. -/
def linkHeader : fictionet_layer_link.Medium → Nat
  | .Ethernet => 14
  | .Ip => 0

/-- The octets of the frame that carries a packet of `packet` octets: on Ethernet at least 60 ("If
necessary, the data field should be padded (with octets of zero) to meet the Ethernet minimum frame
size", RFC 894). -/
def frameOf : fictionet_layer_link.Medium → Nat → Nat
  | .Ethernet, packet => max 60 (14 + packet)
  | .Ip, packet => packet

/-- The packet in the frame. -/
def packetIn (medium : fictionet_layer_link.Medium) (frame : List U8) : List U8 := frame.drop (linkHeader medium)

/-- Its type on Ethernet; bare IP carries IP alone. -/
def typeIs (medium : fictionet_layer_link.Medium) (frame : List U8) (type : Nat) : Prop :=
  match medium with
  | .Ethernet => word frame 12 = type
  | .Ip => True

/-- The TCP segment of the packet, by the length of its IP header. -/
def segmentIn (v6 : Bool) (packet : List U8) : List U8 := packet.drop (if v6 then 40 else octet packet 0 % 16 * 4)

/-- The frame carries a SYN of the flow, with this sequence number. -/
def CarriesSyn (medium : fictionet_layer_link.Medium) (frame : List U8) (d : Flow) (seq : Nat) : Prop :=
  let packet := packetIn medium frame
  let v6 := isV6 d.remote.address
  let segment := segmentIn v6 packet
  (if v6 then
    typeIs medium frame 0x86DD ∧ octet packet 0 / 16 = 6 ∧ octet packet 6 = 6 ∧
      (packet.drop 8).take 16 = octetsOf d.source ∧ (packet.drop 24).take 16 = octetsOf d.remote.address
  else
    typeIs medium frame 0x0800 ∧ octet packet 0 / 16 = 4 ∧ octet packet 9 = 6 ∧
      (packet.drop 12).take 4 = octetsOf d.source ∧ (packet.drop 16).take 4 = octetsOf d.remote.address) ∧
  word segment 0 = d.port.val ∧ word segment 2 = d.remote.port.val ∧ octet segment 13 / 2 % 2 = 1 ∧ long segment 4 = seq

/-- The packet has a TCP segment of the other end of the flow, for this one. -/
def ComesBack (packet : List U8) (d : Flow) : Prop :=
  let v6 := isV6 d.remote.address
  let segment := segmentIn v6 packet
  (if v6 then
    octet packet 6 = 6 ∧ (packet.drop 8).take 16 = octetsOf d.remote.address ∧ (packet.drop 24).take 16 = octetsOf d.source
  else
    octet packet 9 = 6 ∧ (packet.drop 12).take 4 = octetsOf d.remote.address ∧ (packet.drop 16).take 4 = octetsOf d.source) ∧
  word segment 0 = d.remote.port.val ∧ word segment 2 = d.port.val

/-- The frame carries octets of the stream `data` of the flow over IPv4, from its first one on, whose sequence
number is `seq`: it has an ACK and no reset. What follows the packet's own length is padding. -/
def CarriesFirst (medium : fictionet_layer_link.Medium) (frame : List U8) (d : Flow) (seq : Nat) (data : List U8) : Prop :=
  let packet := (packetIn medium frame).take (word (packetIn medium frame) 2)
  let segment := segmentIn false packet
  let octets := segment.drop (octet segment 12 / 16 * 4)
  typeIs medium frame 0x0800 ∧ octet packet 0 / 16 = 4 ∧ octet packet 9 = 6 ∧
  (packet.drop 12).take 4 = octetsOf d.source ∧ (packet.drop 16).take 4 = octetsOf d.remote.address ∧
  word segment 0 = d.port.val ∧ word segment 2 = d.remote.port.val ∧ long segment 4 = seq ∧
  octet segment 13 / 16 % 2 = 1 ∧ octet segment 13 / 4 % 2 = 0 ∧ octets ≠ [] ∧ octets <+: data

/-- The frame asks who has the next hop: an ARP request (RFC 826) or a Neighbor Solicitation
(RFC 4861 4.3). -/
def AsksFor (medium : fictionet_layer_link.Medium) (frame : List U8) (hop : List UInt8) : Prop :=
  medium = .Ethernet ∧
    ((typeIs medium frame 0x0806 ∧ word frame 20 = 1 ∧ ((frame.drop 38).take 4).map (fun b => (⟨b.bv⟩ : UInt8)) = hop) ∨
      (typeIs medium frame 0x86DD ∧ octet frame 20 = 58 ∧ octet frame 54 = 135 ∧
        ((frame.drop 62).take 16).map (fun b => (⟨b.bv⟩ : UInt8)) = hop))

/-- The IPv4 address an ARP reply in the frame says is ours, if it is one. -/
def saysOurs (frame : List U8) : Option Nat :=
  if word frame 12 = 0x0806 ∧ word frame 20 = 2 then some (long frame 28) else none

/-! ## A segment that comes for a connection, over bare IPv4 -/

/-- The frame is one whole IPv4 packet from the peer to us with an intact TCP segment for the flow:
no options, no fragment, and both checksums right (RFC 791 3.1, RFC 9293 3.1). -/
def Intact (d : Flow) (frame : List U8) : Prop :=
  isV6 d.source = false ∧ isV6 d.remote.address = false ∧
  octet frame 0 = 0x45 ∧ word frame 2 = frame.length ∧ 40 ≤ frame.length ∧ word frame 6 % 16384 = 0 ∧
  octet frame 8 ≠ 0 ∧ octet frame 9 = 6 ∧ sum16 (frame.take 20) % 65535 = 0 ∧
  (frame.drop 12).take 4 = octetsOf d.remote.address ∧ (frame.drop 16).take 4 = octetsOf d.source ∧
  word frame 20 = d.remote.port.val ∧ word frame 22 = d.port.val ∧
  (sum16 ((frame.drop 12).take 8) + 6 + (frame.length - 20) + sum16 (frame.drop 20)) % 65535 = 0

/-- It resets the connection that sent the SYN `seq`: "If the RST bit is set ... If the ACK was
acceptable, then ... enter CLOSED state" (RFC 9293 3.10.7.3). -/
def ResetsSyn (d : Flow) (seq : Nat) (frame : List U8) : Prop :=
  Intact d frame ∧ octet frame 32 = 0x50 ∧ octet frame 33 = 0x14 ∧ long frame 28 = (seq + 1) % 2 ^ 32

/-- It answers the SYN `seq` with the SYN `theirs`. -/
def AnswersSyn (d : Flow) (seq theirs : Nat) (frame : List U8) : Prop :=
  Intact d frame ∧ frame.length = 40 ∧ octet frame 32 = 0x50 ∧ octet frame 33 = 0x12 ∧ long frame 24 = theirs ∧
  long frame 28 = (seq + 1) % 2 ^ 32

/-- It has the first octets of the stream after the SYN `theirs`, `window` of them at most. -/
def FirstOctets (d : Flow) (seq theirs window : Nat) (frame : List U8) : Prop :=
  Intact d frame ∧ octet frame 32 = 0x50 ∧ (octet frame 33 = 0x10 ∨ octet frame 33 = 0x18) ∧
  long frame 24 = (theirs + 1) % 2 ^ 32 ∧ long frame 28 = (seq + 1) % 2 ^ 32 ∧
  40 < frame.length ∧ frame.length ≤ 40 + window

end StackAccept
