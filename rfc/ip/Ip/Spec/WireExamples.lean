import Ip.Spec.Ipv6OptionLimits

section

/-!
# RFC examples and rejection checks

The RFC diagrams leave addresses, payload octets and checksum values open.
These fixtures choose documentation addresses, zero TOS and explicit data.
Declared lengths, identifiers, TTLs, offsets and option boundaries come from
the diagrams. The checks use the spec's interpretation and error predicates.
-/

namespace FictionetSpec.Ip
namespace RfcExamples

/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
def header (ihl total flags ttl protocol : Nat) (options : Bytes := []) : Bytes :=
  withChecksum
    ([UInt8.ofNat (64 + ihl), 0] ++ natBytes 2 total ++ [0, 111] ++
      natBytes 2 flags ++ [UInt8.ofNat ttl, UInt8.ofNat protocol, 0, 0,
        192, 0, 2, 1, 198, 51, 100, 2] ++ options) 10

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
/-- RFC 791 Appendix A, example one, figure five. -/
def minimal : Bytes := header 5 21 0 123 1 ++ [42]

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
/-- RFC 791 Appendix A, example two, figures six through eight. The
fragments follow forwarding from TTL 123 to 119 before the split. -/
def original : Bytes := header 5 472 0 123 6 ++ List.replicate 452 42
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def first : Bytes := header 5 276 8192 119 6 ++ List.replicate 256 42
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def last : Bytes := header 5 216 32 119 6 ++ List.replicate 196 42

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
/-- RFC 791 Appendix A, example three, figure nine: x and y are opaque
types; x is repeated with different lengths, followed by NOP and EOL. -/
def withOptions : Bytes :=
  header 8 576 0 123 6 [30, 3, 42, 30, 4, 1, 2, 1, 158, 3, 7, 0] ++
    List.replicate 544 42

/- RFC text (verbatim):
RFC 8200 4.4:
  If Segments Left is zero, the node must ignore the Routing header
  and proceed to process the next header in the packet, whose type
  is identified by the Next Header field in the Routing header.

RFC 8200 4.4:
  If, while processing a received packet, a node encounters a Routing
  header with an unrecognized Routing Type value, the required behavior
  of the node depends on the value of the Segments Left field, as
  follows:

RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.
-/
/-- RFC 8200 section 4's three header-chain diagrams. Routing Type zero
has Segments Left zero, as required by RFC 5095 for an accepted packet. -/
def config6 : Ipv6Config := ⟨fun _ => false, fun n => n == 6, fun _ => 0⟩
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def tcp : Bytes := List.replicate 12 0 ++ [0x50] ++ List.replicate 7 0

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
/-- RFC 8200 Appendix A, examples one, two and both layouts of three.
X=30 and Y=31 are skippable opaque types; data octets are arbitrary. -/
def optionX : Bytes := [30, 12] ++ List.replicate 12 0
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionY : Bytes := [31, 7] ++ List.replicate 7 0
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionsX : Bytes := optionX
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionsY : Bytes := [0] ++ optionY ++ [1, 2, 0, 0]
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionsXY : Bytes := optionX ++ [1, 1, 0] ++ optionY ++ [1, 2, 0, 0]
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionsYX : Bytes := [0] ++ optionY ++ [1, 4, 0, 0, 0, 0] ++ optionX

/- RFC text (verbatim):
RFC 8200 4.2:
  The third-highest-order bit of the Option Type specifies whether or
  not the Option Data of that option can change en route to the
  packet's final destination.  When an Authentication header is present
  in the packet, for any option whose data may change en route, its
  entire Option Data field must be treated as zero-valued octets when
  computing or verifying the packet's authenticating value.

RFC 4302 3.3.3.1.2.1:
  Immutable
          Version
          Payload Length
          Next Header
          Source Address
          Destination Address (without Routing Extension Header)
-/
/-- RFC 8200 4.2; RFC 4302 3.3.3.1.2.1, 3.3.3.1.2.2: an IPv6 packet with
Traffic Class 0xB8, Flow Label 0x12345 and Hop Limit 64, whose Hop-by-Hop
header carries a Quick-Start option (type 0x26, data may change en route; RFC
4782), an RSVP Router Alert (type 5, immutable) and PadN, followed by AH. As AH
authenticates it, the Traffic Class, Flow Label and Hop Limit are zeros and so
is the Quick-Start data; Version, Payload Length, Next Header, the addresses
and the Router Alert are kept. -/
def ahBase (traffic flow : Bytes) (hopLimit : UInt8) : Bytes :=
  traffic ++ flow ++ [0, 24, 0, hopLimit] ++ List.replicate 32 1

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def ahHopByHop (quickStart : Bytes) : Bytes :=
  [51, 1, 0x26, 6] ++ quickStart ++ [5, 2, 0, 1, 1, 0]

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def ahStart : Bytes := [6, 1, 0, 0, 0, 0, 1, 0]

/- RFC text (verbatim):
RFC 4302 3.3.3.1.1.1:
  Immutable
          Version
          Internet Header Length
          Total Length
          Identification
          Protocol (This should be the value for AH.)
          Source Address
          Destination Address (without loose or strict source routing)

RFC 4302 3.3.3.1.1.2:
  For IPv4 (unlike IPv6), there is no mechanism for tagging options as
  mutable in transit.  Hence the IPv4 options are explicitly listed in
  Appendix A and classified as immutable, mutable but predictable, or
  mutable.  For IPv4, the entire option is viewed as a unit; so even
  though the type and length fields within most options are immutable
  in transit, if an option is classified as mutable, the entire option
  is zeroed for ICV computation purposes.

RFC 4302 3.3.3.1.1.1:
  Mutable (zeroed prior to ICV calculation)
          Differentiated Services Code Point (DSCP)
             (6 bits, see RFC 2474 [NBBB98])
          Explicit Congestion Notification (ECN)
             (2 bits, see RFC 3168 [RFB01])
          Flags
          Fragment Offset
          Time to Live (TTL)
          Header Checksum
-/
/-- RFC 4302 3.3.3.1.1.1, 3.3.3.1.1.2, Appendix A1: an IPv4 AH datagram with
DSCP and ECN set, DF set, TTL 64 and a checksum, whose options are a Router
Alert (148, immutable), a Record Route (7, mutable) and End of Options List.
As AH authenticates it, DSCP, ECN, Flags, TTL and the checksum are zeros and
the whole Record Route option is zeros, type and length included; Version,
IHL, Total Length, Identification, Protocol, the addresses, the Router Alert
and End of Options List are kept. -/
def ah4Header (tos flags ttl checksum recordRoute : Bytes) : Bytes :=
  [0x48] ++ tos ++ [0, 44, 0x12, 0x34] ++ flags ++ ttl ++ [51] ++ checksum ++
    [192, 0, 2, 1, 198, 51, 100, 7] ++ [148, 4, 0, 0] ++ recordRoute ++ [0]

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def ah4Start : Bytes := [6, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]

/- RFC text (verbatim):
RFC 4302 3.3.3.1.1.1:
  Immutable
          Version
          Internet Header Length
          Total Length
          Identification
          Protocol (This should be the value for AH.)
          Source Address
          Destination Address (without loose or strict source routing)

RFC 4302 3.3.3.1.1.1:
  Mutable but predictable
          Destination Address (with loose or strict source routing)
-/
/-- RFC 4302 3.3.3.1.1.1, Appendix A1: an AH sender's IPv4 header with a loose
source route via 10.0.0.1 and 10.0.0.2 to 10.0.0.3. In the form the ICV
covers, the Destination Address is the final 10.0.0.3, as at the receiver;
TOS, TTL and the checksum are zeros, and so is the whole source route option;
End of Options List is kept. -/
def ahLsrr4 (tos ttl checksum dst lsrr : Bytes) : Bytes :=
  [0x48] ++ tos ++ [0, 60, 0x12, 0x34, 0, 0] ++ ttl ++ [51] ++ checksum ++
    [192, 0, 2, 1] ++ dst ++ lsrr ++ [0]

/- RFC text (verbatim):
RFC 4302 A2:
  Note that on the receive side, the IP implementation could leave a
  Fragmentation Extension Header in place when it does re-assembly.  If
  this happens, then when AH receives the packet, before doing ICV
  processing, AH MUST "remove" (or skip over) this header and change
  the previous header's "Next Header" field to be the "Next Header"
  field in the Fragmentation Extension Header.
-/
/-- RFC 4302 A2, send side: an IPv6 header chain of Hop-by-Hop (PadN) and an
atomic Fragment header (offset 0, M 0) before AH. The Fragment header is
removed, the Hop-by-Hop Next Header becomes the Fragment header's (51, AH),
and Payload Length loses eight octets. A Fragment header with M set is not
atomic and is kept. -/
def ahFrag6 (payloadLength : Nat) : Bytes :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat payloadLength, 0, 64] ++ List.replicate 16 1 ++
    List.replicate 16 2

/- RFC text (verbatim):
RFC 4302 3.3.3.1.2.1:
  Mutable but predictable
          Destination Address (with Routing Extension Header)

RFC 4302 3.3.3.1.2.1:
  Immutable
          Version
          Payload Length
          Next Header
          Source Address
          Destination Address (without Routing Extension Header)
-/
/-- RFC 4302 3.3.3.1.2.1, A2, Routing (Type 0): sent to the first hop A with a
Type 0 header listing the final destination B and Segments Left 1, the packet
arrives at B with B as its Destination Address, Segments Left 0 and A in the
header, which is the form the sender's ICV covers. -/
def ahRouting6 (dst : Bytes) : Bytes :=
  [0x60, 0, 0, 0, 0, 24, 43, 64] ++ List.replicate 16 1 ++ dst

end RfcExamples

end FictionetSpec.Ip

end
