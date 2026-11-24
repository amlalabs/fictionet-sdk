module
public import AddressesRoutes
@[expose] public section

/-!
# IPv4 IGMPv2 (RFC 2236) and IPv6 MLDv2 (RFC 3810): multicast group management

## MUST and MUST NOT index

Names are in `FictionetSpec.Ip` (with wire helpers in `FictionetSpec.Ip.MulticastWire`
to avoid name collisions with `IpProtoSpec`). A named contract is an obligation, not a
claim that an implementation has proved it. Membership sets are unbounded predicates
(`BitVec 32 → Prop`, `BitVec 128 → Prop`) with no implementation table or arena caps.

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| 2236 2 | Encapsulate IGMP in IPv4 protocol 2 with IP TTL 1 and 8-octet header | `igmpProtocol`, `igmpHeaderLen`, `Igmp2JoinReport`, `Igmp2LeaveMessage`, `Igmp2QueryResponse` |
| 2236 2.1 | Recognize Types 0x11, 0x12, 0x16, 0x17; silently ignore unrecognized types | `Igmp2Kind`, `Igmp2Valid`, `Igmp2Meaning` |
| 2236 2.2 | Max Response Time is meaningful only in Query; zero on send and ignored on receive in all other messages | `Igmp2Meaning`, `Igmp2Encodes` |
| 2236 2.3, 2.5 | Compute checksum over the entire IP payload with field zero on transmit; verify on receive; ignore octets past byte 8 | `MulticastWire.checksumVerifies`, `Igmp2Valid`, `Igmp2Meaning`, `Igmp2Encodes` |
| 2236 2.4 | Group Address is 0 in General Query, queried group in Group-Specific Query, and reported/left group in Report/Leave | `Igmp2Message`, `igmpReportableGroup`, `Igmp2JoinReport`, `Igmp2LeaveMessage`, `Igmp2QueryResponse` |
| 2236 3, 6 | All-systems 224.0.0.1 is always joined, never transitions, and is never reported; join/leave update membership; join sends V2 Report to group; leave sends Leave Group to 224.0.0.2; respond to General and Group-Specific Queries | `igmpReportableGroup`, `Igmp2HostFilter`, `Igmp2JoinTransition`, `Igmp2LeaveTransition`, `Igmp2JoinReport`, `Igmp2LeaveMessage`, `Igmp2QueryResponse` |
| 3810 5 | MLDv2 uses ICMPv6 (Next Header 58), Hop Limit 1, and link-local source (or `::` for Reports prior to link-local acquisition) | `Mld2JoinReport`, `Mld2LeaveReport`, `Mld2QueryResponse`, `mldValidReportSource` |
| 3810 5.1, 5.1.2, 5.1.5, 5.1.10, 5.1.12 | Query uses Type 130, ICMPv6 pseudo-header checksum verified over entire message, 28-octet minimum plus N source addresses, additional octets ignored | `Mld2Query`, `Mld2QueryValid`, `Mld2QueryMeaning` |
| 3810 5.1.3 | Maximum Response Delay derived from Maximum Response Code | `mldMaxResponseDelayMs` |
| 3810 5.1.14, 6.2 | Discard received Queries whose IPv6 source is not a valid link-local address or whose Hop Limit is not 1 | `Mld2QueryResponse` |
| 3810 5.2, 5.2.2, 5.2.10, 5.2.11, 5.2.12 | V2 Report uses Type 143, ICMPv6 checksum verified over entire message, Reserved zero on send, Aux Data Len zero on send, Record Types 1..6 | `Mld2RecordType`, `Mld2ReportRecord`, `Mld2ReportValid`, `Mld2SingleReportMeaning`, `Mld2SingleReportEncodes` |
| 3810 5.2.14 | Send V2 Reports to `FF02::16` | `mldAllMldv2Routers`, `Mld2JoinReport`, `Mld2LeaveReport`, `Mld2QueryResponse` |
| 3810 3, 6, 6.1, 6.3 | Permanently listen to `FF02::1`; never send MLD messages for `FF02::1` or scopes 0 and 1; join/leave update membership; join sends `CHANGE_TO_EXCLUDE_MODE`, leave sends `CHANGE_TO_INCLUDE_MODE`, query response sends `MODE_IS_EXCLUDE` | `mldReportableGroup`, `Mld2HostFilter`, `Mld2JoinTransition`, `Mld2LeaveTransition`, `Mld2JoinReport`, `Mld2LeaveReport`, `Mld2QueryResponse` |

Sources (text checked against https://www.rfc-editor.org/rfc/rfc2236.txt and
https://www.rfc-editor.org/rfc/rfc3810.txt):

* RFC 2236 Internet Group Management Protocol, Version 2 (IGMPv2).
* RFC 3810 Multicast Listener Discovery Version 2 (MLDv2) for IPv6.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-! ## Wire-format, checksum, and address helpers

Scoped under `MulticastWire` so downstream modules can import both `IpProtoSpec`
and `IpMulticastSpec` without name collisions while keeping definitional equality
on `List UInt8` and `WirePrelude` checksums. -/

namespace MulticastWire

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet accessor, no RFC rule).
-/
/-- The octet at offset `i` as a natural number (0 past the end; every use is
guarded by a length check). -/
def byteAt (b : List UInt8) (i : Nat) : Nat := ((b[i]?).map UInt8.toNat).getD 0

/- RFC text (verbatim):
RFC 791 APPENDIX B:
  APPENDIX B:  Data Transmission Order

  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram the octets are transmitted in the order they are numbered.
-/
/-- Big-endian unsigned integer of `n` octets at offset `i` (network byte order,
RFC 791 Appendix B). -/
def beNat (b : List UInt8) (i n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc * 256 + byteAt b (i + k)) 0

/- RFC text (verbatim):
RFC 791 APPENDIX B:
  The order of transmission of the header and data described in this
  document is resolved to the octet level.
-/
/-- Big-endian unsigned 16-bit integer at offset `i` (network byte order). -/
def be16 (b : List UInt8) (i : Nat) : Nat := beNat b i 2

/- RFC text (verbatim):
RFC 791 APPENDIX B:
  The order of transmission of the header and data described in this
  document is resolved to the octet level.
-/
/-- Big-endian unsigned 32-bit integer at offset `i` (network byte order). -/
def be32 (b : List UInt8) (i : Nat) : Nat := beNat b i 4

/- RFC text (verbatim):
RFC 791 APPENDIX B:
  The order of transmission of the header and data described in this
  document is resolved to the octet level.
-/
/-- The `n`-octet big-endian encoding of `x mod 256^n`. -/
def natBytes (n x : Nat) : List UInt8 :=
  (List.range n).map (fun k => UInt8.ofNat ((x / 256 ^ (n - 1 - k)) % 256))

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet update, no RFC rule).
-/
/-- Replace the octets at `off ..< off + v.length` with `v`. -/
def overwrite (b : List UInt8) (off : Nat) (v : List UInt8) : List UInt8 :=
  b.take off ++ v ++ b.drop (off + v.length)

/- RFC text (verbatim):
  None: this definition states no RFC rule (conversion to the prelude's byte type, no RFC rule).
-/
/-- The same octets as the wire prelude's `Wire.Bytes`. -/
def toWire (b : List UInt8) : Wire.Bytes := b.map (fun x => ⟨x.toBitVec⟩)

/- RFC text (verbatim):
RFC 1071 1:
  (1)  Adjacent octets to be checksummed are paired to form 16-bit
       integers, and the 1's complement sum of these 16-bit integers is
       formed.

  (2)  To generate a checksum, the checksum field itself is cleared,
       the 16-bit 1's complement sum is computed over the octets
       concerned, and the 1's complement of this sum is placed in the
       checksum field.

  (3)  To check a checksum, the 1's complement sum is computed over the
       same set of octets, including the checksum field.  If the result
       is all 1 bits (-0 in 1's complement arithmetic), the check
       succeeds.
-/
/-- A received Internet checksum verifies when the 16-bit one's complement sum
over the covered octets, checksum field included, is all ones (`0xffff`). -/
def checksumVerifies (b : List UInt8) : Prop := Wire.onesSum (toWire b) = 65535

/- RFC text (verbatim):
RFC 1071 1:
  (2)  To generate a checksum, the checksum field itself is cleared,
       the 16-bit 1's complement sum is computed over the octets
       concerned, and the 1's complement of this sum is placed in the
       checksum field.
-/
/-- `b` with the 16-bit Internet checksum field at `off` set to the value a
sender writes. -/
def withChecksum (b : List UInt8) (off : Nat) : List UInt8 :=
  let z := overwrite b off [0, 0]
  overwrite z off (natBytes 2 (Wire.internetChecksum (toWire z)))

/- RFC text (verbatim):
RFC 1112 4:
  Host groups are identified by class D IP addresses, i.e., those with
  "1110" as their high-order four bits.
-/
/-- Whether an IPv4 address is a Class D multicast address (`224.0.0.0/4`). -/
def v4IsMulticast (a : BitVec 32) : Prop := a.toNat / 2 ^ 28 = 14

/- RFC text (verbatim):
RFC 3810 5:
  MLDv2 is a sub-protocol of ICMPv6, that is, MLDv2 message types are a
  subset of ICMPv6 messages, and MLDv2 messages are identified in IPv6
  packets by a preceding Next Header value of 58.
-/
/-- IPv6 Next Header value for ICMPv6 (and therefore MLDv2), 58. -/
def nhIcmpv6 : Nat := 58

/- RFC text (verbatim):
RFC 4291 2.7:
  |   8    |  4 |  4 |                  112 bits                   |
  +------ -+----+----+---------------------------------------------+
  |11111111|flgs|scop|                  group ID                   |
  +--------+----+----+---------------------------------------------+

  binary 11111111 at the start of the address identifies the address as
  being a multicast address.
-/
/-- Whether a 128-bit IPv6 address value is in `ff00::/8`. -/
def v6IsMulticast (a : Nat) : Bool := a / 2 ^ 120 = 255

/- RFC text (verbatim):
RFC 4291 2.7:
  scop is a 4-bit multicast scope value used to limit the scope of the
  multicast group.
-/
/-- Four-bit IPv6 multicast scope field (`scop`). -/
def v6MulticastScope (a : Nat) : Nat := (a / 2 ^ 112) % 16

/- RFC text (verbatim):
RFC 4291 2.5.6:
  Link-Local addresses are for use on a single link.  Link-Local
  addresses have the following format:

  |   10     |
  |  bits    |         54 bits         |          64 bits           |
  +----------+-------------------------+----------------------------+
  |1111111010|           0             |       interface ID         |
  +----------+-------------------------+----------------------------+
-/
/-- Whether a 128-bit IPv6 address value lies in the link-local prefix `fe80::/10`. -/
def v6IsLinkLocal (a : Nat) : Bool := a / 2 ^ 118 = 1018

/- RFC text (verbatim):
RFC 8200 8.1:
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                                                               |
  +                                                               +
  |                                                               |
  +                         Source Address                        +
  |                                                               |
  +                                                               +
  |                                                               |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                                                               |
  +                                                               +
  |                                                               |
  +                      Destination Address                      +
  |                                                               |
  +                                                               +
  |                                                               |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                   Upper-Layer Packet Length                   |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                      zero                     |  Next Header  |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
-/
/-- IPv6 upper-layer pseudo-header (40 octets): Source Address, Destination
Address, Upper-Layer Packet Length (32 bits), three zero octets, Next Header. -/
def pseudoHeader6 (src dst : BitVec 128) (len nh : Nat) : List UInt8 :=
  natBytes 16 src.toNat ++ natBytes 16 dst.toNat ++ natBytes 4 len ++ [0, 0, 0, UInt8.ofNat nh]

/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.
-/
/-- ICMPv6 checksum verification over `pseudoHeader6 src dst m.length 58 ++ m`. -/
def icmp6ChecksumVerifies (src dst : BitVec 128) (m : List UInt8) : Prop :=
  checksumVerifies (pseudoHeader6 src dst m.length nhIcmpv6 ++ m)

/-- `v4IsMulticast` agrees with `AddressesRoutes.classify (.v4 a) = .multicast`. -/
theorem v4IsMulticast_iff_classify (a : BitVec 32) :
    v4IsMulticast a ↔ AddressesRoutes.classify (.v4 a) = .multicast := by
  unfold v4IsMulticast AddressesRoutes.classify
  constructor
  · intro h
    have hnz : a.toNat ≠ 0 := by omega
    have h127 : a.toNat / 2 ^ 24 ≠ 127 := by omega
    simp only [hnz, h127, h, ↓reduceIte]
  · intro h
    by_cases h0 : a.toNat = 0
    · simp only [h0, ↓reduceIte] at h; cases h
    · by_cases h127 : a.toNat / 2 ^ 24 = 127
      · simp only [h0, h127, ↓reduceIte] at h; cases h
      · by_cases h14 : a.toNat / 2 ^ 28 = 14
        · exact h14
        · simp only [h0, h127, h14, ↓reduceIte] at h
          split at h
          · cases h
          · split at h <;> cases h

/-- `v6IsMulticast` agrees with `AddressesRoutes.classify (.v6 a) = .multicast`. -/
theorem v6IsMulticast_iff_classify (a : BitVec 128) :
    v6IsMulticast a.toNat = true ↔ AddressesRoutes.classify (.v6 a) = .multicast := by
  unfold v6IsMulticast AddressesRoutes.classify
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have h0 : a.toNat ≠ 0 := by omega
    have h1 : a.toNat ≠ 1 := by omega
    simp only [h0, h1, h, ↓reduceIte]
  · intro h
    by_cases h0 : a.toNat = 0
    · simp only [h0, ↓reduceIte] at h; cases h
    · by_cases h1 : a.toNat = 1
      · simp only [h1, ↓reduceIte] at h; cases h
      · by_cases h255 : a.toNat / 2 ^ 120 = 255
        · exact h255
        · simp only [h0, h1, h255, ↓reduceIte] at h
          split at h <;> cases h

/-- `v6MulticastScope` agrees with `AddressesRoutes.scope6`. -/
theorem v6MulticastScope_eq_scope6 (a : BitVec 128) :
    v6MulticastScope a.toNat = AddressesRoutes.scope6 a := rfl

/-- `v6IsLinkLocal` agrees with `AddressesRoutes.classify (.v6 a) = .linkLocal`. -/
theorem v6IsLinkLocal_iff_classify (a : BitVec 128) :
    v6IsLinkLocal a.toNat = true ↔ AddressesRoutes.classify (.v6 a) = .linkLocal := by
  unfold v6IsLinkLocal AddressesRoutes.classify
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have h0 : a.toNat ≠ 0 := by omega
    have h1 : a.toNat ≠ 1 := by omega
    have h255 : a.toNat / 2 ^ 120 ≠ 255 := by omega
    have hll : a.toNat / 2 ^ 118 = 0x3fa := by omega
    simp only [h0, h1, h255, hll, ↓reduceIte]
  · intro h
    by_cases h0 : a.toNat = 0
    · simp only [h0, ↓reduceIte] at h; cases h
    · by_cases h1 : a.toNat = 1
      · simp only [h1, ↓reduceIte] at h; cases h
      · by_cases h255 : a.toNat / 2 ^ 120 = 255
        · simp only [h0, h1, h255, ↓reduceIte] at h; cases h
        · by_cases hll : a.toNat / 2 ^ 118 = 0x3fa
          · omega
          · simp only [h0, h1, h255, hll, ↓reduceIte] at h; cases h

end MulticastWire

/-! ## Helper for 128-bit big-endian IPv6 addresses -/

/- RFC text (verbatim):
RFC 791 APPENDIX B:
  APPENDIX B:  Data Transmission Order

  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram the octets are transmitted in the order they are numbered.
-/
/-- Big-endian unsigned 128-bit integer at offset `i` (network byte order). -/
def be128 (b : List UInt8) (i : Nat) : Nat := MulticastWire.beNat b i 16

/-! # Part 1. IGMPv2 (RFC 2236) -/

/- RFC text (verbatim):
RFC 2236 2:
  IGMP messages are encapsulated in IP datagrams, with an IP protocol number
  of 2.
-/
/-- IPv4 Protocol number for IGMP (RFC 2236 section 2). -/
def igmpProtocol : Nat := 2

/- RFC text (verbatim):
RFC 2236 2:
  All IGMP messages of concern to hosts have the following
  format:

   0                   1                   2                   3
   0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |      Type     | Max Resp Time |           Checksum            |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                         Group Address                         |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
-/
/-- The fixed eight-octet length of an IGMPv2 message (RFC 2236 section 2). -/
def igmpHeaderLen : Nat := 8

/- RFC text (verbatim):
RFC 2236 3:
  A General Query is addressed to the all-systems multicast group (224.0.0.1),
  has a Group Address field of 0, and has a Max Response Time of [Query Response
  Interval].
-/
/-- The all-systems IPv4 multicast group, `224.0.0.1` (RFC 2236 sections 3 and 6). -/
def igmpAllSystems : BitVec 32 := 0xe0000001#32

/- RFC text (verbatim):
RFC 2236 3:
  When a host leaves a multicast group, if it was the last host to
  reply to a Query with a Membership Report for that group, it SHOULD
  send a Leave Group message to the all-routers multicast group
  (224.0.0.2).
-/
/-- The all-routers IPv4 multicast group, `224.0.0.2` (RFC 2236 sections 3 and 6). -/
def igmpAllRouters : BitVec 32 := 0xe0000002#32

/- RFC text (verbatim):
RFC 2236 2.1:
  There are three types of IGMP messages of concern to the host-
  router interaction:

  0x11 = Membership Query
       There are two sub-types of Membership Query messages:
       - General Query, used to learn which groups have members on an
         attached network.
       - Group-Specific Query, used to learn if a particular group
         has any members on an attached network.

       These two messages are differentiated by the Group Address, as
       described in section 1.4 .  Membership Query messages are
       referred to simply as "Query" messages.

  0x16 = Version 2 Membership Report

  0x17 = Leave Group

  There is an additional type of message, for backwards-compatibility
  with IGMPv1:

  0x12 = Version 1 Membership Report
-/
/-- The four IGMP message types recognized by IGMPv2 (RFC 2236 section 2.1). -/
inductive Igmp2Kind where
  | query
  | v1Report
  | v2Report
  | leave
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2236 2.1:
  0x11 = Membership Query
       There are two sub-types of Membership Query messages:
       - General Query, used to learn which groups have members on an
         attached network.
       - Group-Specific Query, used to learn if a particular group
         has any members on an attached network.

       These two messages are differentiated by the Group Address, as
       described in section 1.4 .  Membership Query messages are
       referred to simply as "Query" messages.

  0x16 = Version 2 Membership Report

  0x17 = Leave Group

  There is an additional type of message, for backwards-compatibility
  with IGMPv1:

  0x12 = Version 1 Membership Report
-/
/-- Wire Type octet for each `Igmp2Kind` (RFC 2236 section 2.1). -/
def Igmp2Kind.wireType : Igmp2Kind → Nat
  | .query => 0x11
  | .v1Report => 0x12
  | .v2Report => 0x16
  | .leave => 0x17

/- RFC text (verbatim):
RFC 2236 2.1:
  Unrecognized message types should be silently ignored.  New message
  types may be used by newer versions of IGMP, by multicast routing
  protocols, or other uses.
-/
/-- Maps a wire Type octet to a recognized `Igmp2Kind`, or `none` if unrecognized. -/
def Igmp2Kind.ofWireType : Nat → Option Igmp2Kind
  | 0x11 => some .query
  | 0x12 => some .v1Report
  | 0x16 => some .v2Report
  | 0x17 => some .leave
  | _ => none

/- RFC text (verbatim):
RFC 2236 2.2:
  The Max Response Time field is meaningful only in Membership Query
  messages, and specifies the maximum allowed time before sending a
  responding report in units of 1/10 second.  In all other messages, it
  is set to zero by the sender and ignored by receivers.

RFC 2236 2.4:
  In a Membership Query message, the group address field is set to zero
  when sending a General Query, and set to the group address being
  queried when sending a Group-Specific Query.

  In a Membership Report or Leave Group message, the group address
  field holds the IP multicast group address of the group being
  reported or left.
-/
/-- Decoded IGMPv2 message fields (RFC 2236 sections 2.1, 2.2, and 2.4). -/
structure Igmp2Message where
  kind : Igmp2Kind
  maxRespTime : BitVec 8
  group : BitVec 32
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2236 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the whole IGMP message (the entire IP payload).  For computing
  the checksum, the checksum field is set to zero.  When transmitting
  packets, the checksum MUST be computed and inserted into this field.
  When receiving packets, the checksum MUST be verified before
  processing a packet.

RFC 2236 2.5:
  Note that IGMP messages may be longer than 8 octets, especially
  future backwards-compatible versions of IGMP.  As long as the Type is
  one that is recognized, an IGMPv2 implementation MUST ignore anything
  past the first 8 octets while processing the packet.  However, the
  IGMP checksum is always computed over the whole IP payload, not just
  over the first 8 octets.

RFC 2236 6:
  To be valid, the Query message must be at least 8 octets long, and
  have a correct IGMP checksum.
-/
/-- Wire-level validity of a received IGMPv2 message: at least 8 octets,
verified Internet checksum over the entire IP payload, and a recognized type. -/
def Igmp2Valid (m : List UInt8) : Prop :=
  m.length ≥ igmpHeaderLen ∧
  MulticastWire.checksumVerifies m ∧
  (Igmp2Kind.ofWireType (MulticastWire.byteAt m 0)).isSome = true

/- RFC text (verbatim):
RFC 2236 2.2:
  The Max Response Time field is meaningful only in Membership Query
  messages, and specifies the maximum allowed time before sending a
  responding report in units of 1/10 second.  In all other messages, it
  is set to zero by the sender and ignored by receivers.

RFC 2236 2.5:
  As long as the Type is one that is recognized, an IGMPv2
  implementation MUST ignore anything past the first 8 octets while
  processing the packet.
-/
/-- Meaning of an IGMPv2 message's first eight octets (ignoring any octets past
byte 8 and ignoring Max Response Time for non-Query messages). -/
def Igmp2Meaning (m : List UInt8) : Option Igmp2Message :=
  if m.length < igmpHeaderLen then
    none
  else
    match Igmp2Kind.ofWireType (MulticastWire.byteAt m 0) with
    | none => none
    | some k =>
        some {
          kind := k
          maxRespTime := if k = .query then BitVec.ofNat 8 (MulticastWire.byteAt m 1) else 0#8
          group := BitVec.ofNat 32 (MulticastWire.be32 m 4)
        }

/- RFC text (verbatim):
RFC 2236 2.2:
  The Max Response Time field is meaningful only in Membership Query
  messages, and specifies the maximum allowed time before sending a
  responding report in units of 1/10 second.  In all other messages, it
  is set to zero by the sender and ignored by receivers.

RFC 2236 2.3:
  For computing the checksum, the checksum field is set to zero.  When
  transmitting packets, the checksum MUST be computed and inserted into
  this field.
-/
/-- `m` is the exact eight-octet IGMPv2 wire encoding of `msg`: valid checksum
written at offset 2, Max Response Time zero for non-Query messages, and meaning
`msg`. -/
def Igmp2Encodes (msg : Igmp2Message) (m : List UInt8) : Prop :=
  m.length = igmpHeaderLen ∧
  Igmp2Valid m ∧
  Igmp2Meaning m = some msg ∧
  m = MulticastWire.withChecksum m 2 ∧
  (msg.kind ≠ .query → MulticastWire.byteAt m 1 = 0)

/- RFC text (verbatim):
RFC 2236 2.4:
  In a Membership Report or Leave Group message, the group address
  field holds the IP multicast group address of the group being
  reported or left.

RFC 2236 6:
  The all-systems group (address 224.0.0.1) is handled as a special
  case.  The host starts in Idle Member state for that group on every
  interface, never transitions to another state, and never sends a
  report for that group.
-/
/-- An IPv4 multicast group address eligible for IGMPv2 membership transitions
and reports: a Class D multicast address (`224.0.0.0/4`) other than the
all-systems group `224.0.0.1` (RFC 2236 sections 2.4 and 6). -/
def igmpReportableGroup (g : BitVec 32) : Prop :=
  MulticastWire.v4IsMulticast g ∧ g ≠ igmpAllSystems

/- RFC text (verbatim):
RFC 2236 6:
  The all-systems group (address 224.0.0.1) is handled as a special
  case.  The host starts in Idle Member state for that group on every
  interface, never transitions to another state, and never sends a
  report for that group.
-/
/-- IPv4 multicast destinations a host accepts on an interface with joined
groups `joined`: always the all-systems group `224.0.0.1`, plus any Class D
multicast group the host has joined. -/
def Igmp2HostFilter (joined : BitVec 32 → Prop) (dst : BitVec 32) : Prop :=
  dst = igmpAllSystems ∨ (MulticastWire.v4IsMulticast dst ∧ joined dst)

/- RFC text (verbatim):
RFC 2236 3:
  When a host joins a multicast group, it should immediately transmit
  an unsolicited Version 2 Membership Report for that group, in case it
  is the first member of that group on the network.

RFC 2236 6:
  The all-systems group (address 224.0.0.1) is handled as a special
  case.  The host starts in Idle Member state for that group on every
  interface, never transitions to another state, and never sends a
  report for that group.
-/
/-- Pure RFC IGMPv2 host membership join transition (no table-size cap):
joining a reportable multicast group `group` adds `group` to the interface's
membership predicate `joined` without affecting other groups. -/
def Igmp2JoinTransition (joined joined' : BitVec 32 → Prop) (group : BitVec 32) : Prop :=
  igmpReportableGroup group ∧
  ∀ a, joined' a ↔ joined a ∨ a = group

/- RFC text (verbatim):
RFC 2236 3:
  When a host leaves a multicast group, if it was the last host to
  reply to a Query with a Membership Report for that group, it SHOULD
  send a Leave Group message to the all-routers multicast group
  (224.0.0.2).

RFC 2236 6:
  The all-systems group (address 224.0.0.1) is handled as a special
  case.  The host starts in Idle Member state for that group on every
  interface, never transitions to another state, and never sends a
  report for that group.
-/
/-- Pure RFC IGMPv2 host membership leave transition (no table-size cap):
leaving a reportable multicast group `group` removes `group` from the
interface's membership predicate `joined` without affecting other groups (and
never transitions `224.0.0.1`). -/
def Igmp2LeaveTransition (joined joined' : BitVec 32 → Prop) (group : BitVec 32) : Prop :=
  igmpReportableGroup group ∧
  ∀ a, joined' a ↔ joined a ∧ a ≠ group

/- RFC text (verbatim):
RFC 2236 2:
  IGMP messages are encapsulated in IP datagrams, with an IP protocol number
  of 2.  All IGMP messages described in this document are sent with IP
  TTL 1, and contain the IP Router Alert option [RFC 2113] in their IP
  header.

RFC 2236 3:
  When a host joins a multicast group, it should immediately transmit
  an unsolicited Version 2 Membership Report for that group, in case it
  is the first member of that group on the network.

RFC 2236 6:
  - "send report" for the group on the interface.  The type of report
    is determined by the state of the interface.  The Report Message is
    sent to the group being reported.
-/
/-- An unsolicited IGMPv2 Membership Report transmitted when joining `group`:
protocol 2, IP TTL 1, destination equal to `group`, and an encoded Version 2
Membership Report for `group` (never sent for `224.0.0.1`). -/
def Igmp2JoinReport (group dst : BitVec 32) (ttl proto : Nat) (m : List UInt8) : Prop :=
  igmpReportableGroup group ∧
  dst = group ∧
  ttl = 1 ∧
  proto = igmpProtocol ∧
  Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := group } m

/- RFC text (verbatim):
RFC 2236 3:
  When a host leaves a multicast group, if it was the last host to
  reply to a Query with a Membership Report for that group, it SHOULD
  send a Leave Group message to the all-routers multicast group
  (224.0.0.2).

RFC 2236 6:
  - "send leave" for the group on the interface.  If the interface
    state says the Querier is running IGMPv1, this action SHOULD be
    skipped.  If the flag saying we were the last host to report is
    cleared, this action MAY be skipped.  The Leave Message is sent to
    the ALL-ROUTERS group (224.0.0.2).
-/
/-- An IGMPv2 Leave Group message transmitted when leaving `group`: protocol 2,
IP TTL 1, destination `224.0.0.2`, and an encoded Leave Group message naming
`group` (never sent for `224.0.0.1`). -/
def Igmp2LeaveMessage (group dst : BitVec 32) (ttl proto : Nat) (m : List UInt8) : Prop :=
  igmpReportableGroup group ∧
  dst = igmpAllRouters ∧
  ttl = 1 ∧
  proto = igmpProtocol ∧
  Igmp2Encodes { kind := .leave, maxRespTime := 0#8, group := group } m

/- RFC text (verbatim):
RFC 2236 3:
  When a host receives a General Query, it sets delay timers for each
  group (excluding the all-systems group) of which it is a member on
  the interface from which it received the query.  Each timer is set to
  a different random value, using the highest clock granularity
  available on the host, selected from the range (0, Max Response Time]
  with Max Response Time as specified in the Query packet.  When a host
  receives a Group-Specific Query, it sets a delay timer to a random
  value selected from the range (0, Max Response Time] as above for the
  group being queried if it is a member on the interface from which it
  received the query.

  When a group's timer expires, the host multicasts a Version 2
  Membership Report to the group, with IP TTL of 1.

RFC 2236 6:
  The group address in the IGMP header must either be zero (a General
  Query) or a valid multicast group address (a Group-Specific Query).
  A General Query applies to all memberships on the interface from
  which the Query is received.  A Group-Specific Query applies to
  membership in a single group on the interface from which the Query
  is received.  Queries are ignored for memberships in the Non-Member
  state.
-/
/-- An IGMPv2 Version 2 Membership Report sent in response to a received
Membership Query `q` on an interface with memberships `joined`: `q` is a
General Query (`group = 0`) or a Group-Specific Query for `group`, the host
belongs to `group` (excluding `224.0.0.1`), and the report is sent to `group`
with IP TTL 1 and protocol 2. -/
def Igmp2QueryResponse
    (joined : BitVec 32 → Prop)
    (q : Igmp2Message)
    (group dst : BitVec 32)
    (ttl proto : Nat)
    (m : List UInt8) : Prop :=
  q.kind = .query ∧
  igmpReportableGroup group ∧
  joined group ∧
  (q.group = 0#32 ∨ q.group = group) ∧
  dst = group ∧
  ttl = 1 ∧
  proto = igmpProtocol ∧
  Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := group } m

/-! # Part 2. MLDv2 (RFC 3810) -/

/- RFC text (verbatim):
RFC 3810 5:
  There are two MLD message types of concern to the MLDv2 protocol
  described in this document:

  o  Multicast Listener Query (Type = decimal 130)

  o  Version 2 Multicast Listener Report (Type = decimal 143).  See
     section 11 for IANA considerations.
-/
/-- ICMPv6 Type for MLDv2 Multicast Listener Query (RFC 3810 section 5). -/
def mldQueryType : Nat := 130

/- RFC text (verbatim):
RFC 3810 5:
  o  Version 2 Multicast Listener Report (Type = decimal 143).  See
     section 11 for IANA considerations.
-/
/-- ICMPv6 Type for MLDv2 Version 2 Multicast Listener Report (RFC 3810 section 5). -/
def mldV2ReportType : Nat := 143

/- RFC text (verbatim):
RFC 3810 5.1:
  In MLDv2, General Queries are sent to the link-scope all-nodes
  multicast address (FF02::1).
-/
/-- Link-scope all-nodes IPv6 multicast address `FF02::1` (RFC 3810 sections 5.1.15 and 6). -/
def mldAllNodes : BitVec 128 := BitVec.ofNat 128 (0xff02 * 2 ^ 112 + 1)

/- RFC text (verbatim):
RFC 3810 5.2.14:
  Version 2 Multicast Listener Reports are sent with an IP destination
  address of FF02:0:0:0:0:0:0:16, to which all MLDv2-capable multicast
  routers listen (see section 11 for IANA considerations related to
  this special destination address).
-/
/-- All MLDv2-capable routers IPv6 multicast address `FF02::16` (RFC 3810 section 5.2.14). -/
def mldAllMldv2Routers : BitVec 128 := BitVec.ofNat 128 (0xff02 * 2 ^ 112 + 0x16)

/- RFC text (verbatim):
RFC 3810 5.1:
  For example, on an Ethernet link with an MTU of 1500 octets, the
  IPv6 header (40 octets) together with the Hop-By-Hop Extension Header
  (8 octets) that includes the Router Alert option consume 48 octets;
  the MLD fields up to the Number of Sources (N) field consume 28
  octets; thus, there are 1424 octets left for source addresses, which
  limits the number of source addresses to 89 (1424/16).
-/
/-- Minimum byte length of an MLDv2 Multicast Listener Query (RFC 3810 section 5.1.10). -/
def mldQueryMinLen : Nat := 28

/- RFC text (verbatim):
RFC 3810 5.2:
   0                   1                   2                   3
   0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |  Type = 143   |    Reserved   |           Checksum            |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |           Reserved            |Nr of Mcast Address Records (M)|
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
-/
/-- Fixed header byte length of a Version 2 Multicast Listener Report (RFC 3810 section 5.2). -/
def mldReportHeaderLen : Nat := 8

/- RFC text (verbatim):
RFC 3810 5.2:
  Each Multicast Address Record has the following internal format:

  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |  Record Type  |  Aux Data Len |     Number of Sources (N)     |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                                                               |
  *                                                               *
  |                                                               |
  *                       Multicast Address                       *
  |                                                               |
  *                                                               *
  |                                                               |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
-/
/-- Fixed header byte length of a Multicast Address Record (RFC 3810 section 5.2). -/
def mldRecordHeaderLen : Nat := 20

/- RFC text (verbatim):
RFC 3810 5.2:
  Version 2 Multicast Listener Reports are sent by IP nodes to report
  (to neighboring routers) the current multicast listening state, or
  changes in the multicast listening state, of their interfaces.
-/
/-- Byte length of a Version 2 Multicast Listener Report carrying one
Multicast Address Record with zero sources and zero auxiliary data. -/
def mldSingleReportLen : Nat := mldReportHeaderLen + mldRecordHeaderLen

/- RFC text (verbatim):
RFC 3810 5.2.12:
  Value  Name and Meaning
  -----  ----------------
    1    MODE_IS_INCLUDE - indicates that the interface has a filter
         mode of INCLUDE for the specified multicast address.  The
         Source Address [i] fields in this Multicast Address Record
         contain the interface's source list for the specified
         multicast address.  A MODE_IS_INCLUDE Record is never sent
         with an empty source list.

    2    MODE_IS_EXCLUDE - indicates that the interface has a filter
         mode of EXCLUDE for the specified multicast address.  The
         Source Address [i] fields in this Multicast Address Record
         contain the interface's source list for the specified
         multicast address, if it is non-empty.

RFC 3810 5.2.12:
  3    CHANGE_TO_INCLUDE_MODE - indicates that the interface has
       changed to INCLUDE filter mode for the specified multicast
       address.  The Source Address [i] fields in this Multicast
       Address Record contain the interface's new source list for
       the specified multicast address, if it is non-empty.

  4    CHANGE_TO_EXCLUDE_MODE - indicates that the interface has
       changed to EXCLUDE filter mode for the specified multicast
       address.  The Source Address [i] fields in this Multicast
       Address Record contain the interface's new source list for
       the specified multicast address, if it is non-empty.

RFC 3810 5.2.12:
  5    ALLOW_NEW_SOURCES - indicates that the Source Address [i]
       fields in this Multicast Address Record contain a list of
       the additional sources that the node wishes to listen to,
       for packets sent to the specified multicast address.  If
       the change was to an INCLUDE source list, these are the
       addresses that were added to the list; if the change was to
       an EXCLUDE source list, these are the addresses that were
       deleted from the list.

  6    BLOCK_OLD_SOURCES - indicates that the Source Address [i]
       fields in this Multicast Address Record contain a list of
       the sources that the node no longer wishes to listen to,
       for packets sent to the specified multicast address.
-/
/-- Multicast Address Record types in a Version 2 Multicast Listener Report
(RFC 3810 section 5.2.12). -/
inductive Mld2RecordType where
  | modeIsInclude
  | modeIsExclude
  | changeToInclude
  | changeToExclude
  | allowNewSources
  | blockOldSources
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 3810 5.2.12:
  The Record Type of a Current State Record may be one of the
  following two values:

  Value  Name and Meaning
  -----  ----------------
    1    MODE_IS_INCLUDE - indicates that the interface has a filter
         mode of INCLUDE for the specified multicast address.

RFC 3810 5.2.12:
  2    MODE_IS_EXCLUDE - indicates that the interface has a filter
       mode of EXCLUDE for the specified multicast address.

RFC 3810 5.2.12:
  3    CHANGE_TO_INCLUDE_MODE - indicates that the interface has
       changed to INCLUDE filter mode for the specified multicast
       address.

RFC 3810 5.2.12:
  4    CHANGE_TO_EXCLUDE_MODE - indicates that the interface has
       changed to EXCLUDE filter mode for the specified multicast
       address.

RFC 3810 5.2.12:
  5    ALLOW_NEW_SOURCES - indicates that the Source Address [i]
       fields in this Multicast Address Record contain a list of
       the additional sources that the node wishes to listen to,
       for packets sent to the specified multicast address.

RFC 3810 5.2.12:
  6    BLOCK_OLD_SOURCES - indicates that the Source Address [i]
       fields in this Multicast Address Record contain a list of
       the sources that the node no longer wishes to listen to,
       for packets sent to the specified multicast address.
-/
/-- Wire Record Type octet for each `Mld2RecordType` (RFC 3810 section 5.2.12). -/
def Mld2RecordType.wireType : Mld2RecordType → Nat
  | .modeIsInclude => 1
  | .modeIsExclude => 2
  | .changeToInclude => 3
  | .changeToExclude => 4
  | .allowNewSources => 5
  | .blockOldSources => 6

/- RFC text (verbatim):
RFC 3810 5.2.12:
  Multicast Address Records with an unrecognized Record Type value MUST
  be silently ignored, with the rest of the report being processed.
-/
/-- Maps a wire Record Type octet to a recognized `Mld2RecordType`, or `none`
when unrecognized. -/
def Mld2RecordType.ofWireType : Nat → Option Mld2RecordType
  | 1 => some .modeIsInclude
  | 2 => some .modeIsExclude
  | 3 => some .changeToInclude
  | 4 => some .changeToExclude
  | 5 => some .allowNewSources
  | 6 => some .blockOldSources
  | _ => none

/- RFC text (verbatim):
RFC 3810 5.1.3:
  If Maximum Response Code < 32768,
     Maximum Response Delay = Maximum Response Code

  If Maximum Response Code >=32768, Maximum Response Code represents a
  floating-point value as follows:

      0 1 2 3 4 5 6 7 8 9 A B C D E F
     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
     |1| exp |          mant         |
     +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+

  Maximum Response Delay = (mant | 0x1000) << (exp+3)
-/
/-- Maximum Response Delay in milliseconds derived from the 16-bit Maximum
Response Code (RFC 3810 section 5.1.3). -/
def mldMaxResponseDelayMs (code : Nat) : Nat :=
  if code < 32768 then
    code
  else
    let exp := (code / 4096) % 8
    let mant := code % 4096
    (mant + 4096) * 2 ^ (exp + 3)

/- RFC text (verbatim):
RFC 3810 5.1.3:
  The Maximum Response Code field specifies the maximum time allowed
  before sending a responding Report.

RFC 3810 5.1.5:
  For a General Query, the Multicast Address field is set to zero.  For
  a Multicast Address Specific Query or Multicast Address and Source
  Specific Query, it is set to the multicast address being queried (see
  section 5.1.10, below).

RFC 3810 5.1:
  The Number of Sources (N) field specifies how many source addresses
  are present in the Query.
-/
/-- Decoded MLDv2 Multicast Listener Query header fields (RFC 3810 section 5.1). -/
structure Mld2Query where
  maxRespCode : BitVec 16
  multicastAddress : BitVec 128
  numSources : BitVec 16
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 3810 5.2.5:
  It specifies the type of the Multicast Address Record.  See section
  5.2.12 for a detailed description of the different possible Record
  Types.

RFC 3810 5.2.8:
  The Multicast Address field contains the multicast address to which
  this Multicast Address Record pertains.
-/
/-- Decoded single-record MLDv2 Multicast Address Record with empty source
list (RFC 3810 section 5.2). -/
structure Mld2ReportRecord where
  recordType : Mld2RecordType
  multicastAddress : BitVec 128
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 3810 5.1.2:
  The standard ICMPv6 checksum; it covers the entire MLDv2 message,
  plus a "pseudo-header" of IPv6 header fields [RFC2463].  For
  computing the checksum, the Checksum field is set to zero.  When a
  packet is received, the checksum MUST be verified before processing
  it.

RFC 3810 5.1:
  If the Payload Length field in the IPv6 header of a received Query
  indicates that there are additional octets of data present, beyond
  the fields described here, MLDv2 implementations MUST include those
  octets in the computation to verify the received MLD Checksum, but
  MUST otherwise ignore those additional octets.
-/
/-- Wire-level validity of a received MLDv2 Multicast Listener Query: at least
28 octets plus `16 * N` source address octets, Type 130, and verified ICMPv6
pseudo-header checksum over the entire message `m`. -/
def Mld2QueryValid (src dst : BitVec 128) (m : List UInt8) : Prop :=
  m.length ≥ mldQueryMinLen ∧
  MulticastWire.icmp6ChecksumVerifies src dst m ∧
  MulticastWire.byteAt m 0 = mldQueryType ∧
  m.length ≥ mldQueryMinLen + MulticastWire.be16 m 26 * 16

/- RFC text (verbatim):
RFC 3810 5.1:
   0                   1                   2                   3
   0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |  Type = 130   |      Code     |           Checksum            |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |    Maximum Response Code      |           Reserved            |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                                                               |
  *                                                               *
  |                                                               |
  *                       Multicast Address                       *
  |                                                               |
  *                                                               *
  |                                                               |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  | Resv  |S| QRV |     QQIC      |     Number of Sources (N)     |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+

RFC 3810 5.1.1:
  Initialized to zero by the sender; ignored by receivers.

RFC 3810 5.1.4:
  Initialized to zero by the sender; ignored by receivers.
-/
/-- Decoded meaning of an MLDv2 Multicast Listener Query's header fields
(RFC 3810 section 5.1). -/
def Mld2QueryMeaning (m : List UInt8) : Option Mld2Query :=
  if m.length < mldQueryMinLen then
    none
  else if MulticastWire.byteAt m 0 ≠ mldQueryType then
    none
  else if m.length < mldQueryMinLen + MulticastWire.be16 m 26 * 16 then
    none
  else
    some {
      maxRespCode := BitVec.ofNat 16 (MulticastWire.be16 m 4)
      multicastAddress := BitVec.ofNat 128 (be128 m 8)
      numSources := BitVec.ofNat 16 (MulticastWire.be16 m 26)
    }

/- RFC text (verbatim):
RFC 3810 5.2:
   0                   1                   2                   3
   0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |  Type = 143   |    Reserved   |           Checksum            |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |           Reserved            |Nr of Mcast Address Records (M)|
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+

RFC 3810 5.2.2:
  The standard ICMPv6 checksum; it covers the entire MLDv2 message,
  plus a "pseudo-header" of IPv6 header fields [RFC2460, RFC2463].  In
  order to compute the checksum, the Checksum field is set to zero.
  When a packet is received, the checksum MUST be verified before
  processing it.

RFC 3810 5.2.11:
  If the Payload Length field in the IPv6 header of a received Report
  indicates that there are additional octets of data present, beyond
  the last Multicast Address Record, MLDv2 implementations MUST include
  those octets in the computation to verify the received MLD Checksum,
  but MUST otherwise ignore those additional octets.
-/
/-- Wire-level validity of a received MLDv2 Version 2 Multicast Listener Report:
at least the 8-octet report header, Type 143, and verified ICMPv6 pseudo-header
checksum over the entire message `m` (with no cap on record count or trailing
octets). -/
def Mld2ReportValid (src dst : BitVec 128) (m : List UInt8) : Prop :=
  m.length ≥ mldReportHeaderLen ∧
  MulticastWire.icmp6ChecksumVerifies src dst m ∧
  MulticastWire.byteAt m 0 = mldV2ReportType

/- RFC text (verbatim):
RFC 3810 5.2.6:
  The Aux Data Len field contains the length of the Auxiliary Data
  Field in this Multicast Address Record, in units of 32-bit words.  It
  may contain zero, to indicate the absence of any auxiliary data.

RFC 3810 5.2.10:
  Therefore, implementations of MLDv2 MUST NOT include any auxiliary
  data (i.e., MUST set the Aux Data Len field to zero) in any
  transmitted Multicast Address Record, and MUST ignore any such data
  present in any received Multicast Address Record.

RFC 3810 5.2.11:
  If the Payload Length field in the IPv6 header of a received Report
  indicates that there are additional octets of data present, beyond
  the last Multicast Address Record, MLDv2 implementations MUST include
  those octets in the computation to verify the received MLD Checksum,
  but MUST otherwise ignore those additional octets.
-/
/-- Decoded meaning of the first Multicast Address Record in a Version 2
Multicast Listener Report (RFC 3810 section 5.2). -/
def Mld2SingleReportMeaning (m : List UInt8) : Option Mld2ReportRecord :=
  if m.length < mldSingleReportLen then
    none
  else if MulticastWire.byteAt m 0 ≠ mldV2ReportType then
    none
  else if MulticastWire.be16 m 6 = 0 then
    none
  else if m.length < mldSingleReportLen + MulticastWire.be16 m 10 * 16 + MulticastWire.byteAt m 9 * 4 then
    none
  else
    match Mld2RecordType.ofWireType (MulticastWire.byteAt m 8) with
    | none => none
    | some rt =>
        some {
          recordType := rt
          multicastAddress := BitVec.ofNat 128 (be128 m 12)
        }

/- RFC text (verbatim):
RFC 3810 5.2.1:
  The Reserved fields are set to zero on transmission, and ignored on
  reception.

RFC 3810 5.2.2:
  The standard ICMPv6 checksum; it covers the entire MLDv2 message,
  plus a "pseudo-header" of IPv6 header fields [RFC2460, RFC2463].  In
  order to compute the checksum, the Checksum field is set to zero.
  When a packet is received, the checksum MUST be verified before
  processing it.

RFC 3810 5.2.10:
  Therefore, implementations of MLDv2 MUST NOT include any auxiliary
  data (i.e., MUST set the Aux Data Len field to zero) in any
  transmitted Multicast Address Record

RFC 3810 5.2.11:
  When sending a Report, an MLDv2 implementation MUST NOT include
  additional octets beyond the last Multicast Address Record.
-/
/-- `m` is the exact 28-octet Version 2 Multicast Listener Report encoding a
single Multicast Address Record `rec` with zero sources, zero auxiliary data,
zero Reserved fields, and the ICMPv6 pseudo-header checksum at offset 2
(offset 42 in `pseudoHeader6 ++ m`). -/
def Mld2SingleReportEncodes
    (src dst : BitVec 128)
    (rec : Mld2ReportRecord)
    (m : List UInt8) : Prop :=
  m.length = mldSingleReportLen ∧
  MulticastWire.byteAt m 0 = mldV2ReportType ∧
  MulticastWire.byteAt m 1 = 0 ∧
  MulticastWire.be16 m 4 = 0 ∧
  MulticastWire.be16 m 6 = 1 ∧
  MulticastWire.byteAt m 8 = rec.recordType.wireType ∧
  MulticastWire.byteAt m 9 = 0 ∧
  MulticastWire.be16 m 10 = 0 ∧
  be128 m 12 = rec.multicastAddress.toNat ∧
  MulticastWire.icmp6ChecksumVerifies src dst m ∧
  (MulticastWire.pseudoHeader6 src dst m.length MulticastWire.nhIcmpv6 ++ m) =
    MulticastWire.withChecksum
      (MulticastWire.pseudoHeader6 src dst m.length MulticastWire.nhIcmpv6 ++ m) 42

/- RFC text (verbatim):
RFC 3810 6:
  The link-scope all-nodes multicast address, (FF02::1), is handled as
  a special case.  On all nodes -- that is all hosts and routers,
  including multicast routers -- listening to packets destined to the
  all-nodes multicast address, from all sources, is permanently enabled
  on all interfaces on which multicast listening is supported.  No MLD
  messages are ever sent regarding neither the link-scope all-nodes
  multicast address, nor any multicast address of scope 0 (reserved) or
  1 (node-local).
-/
/-- An IPv6 multicast address for which MLDv2 reports may be sent: multicast,
not `FF02::1`, and of scope at least 2 (excluding reserved scope 0 and
interface-local scope 1). -/
def mldReportableGroup (g : BitVec 128) : Prop :=
  MulticastWire.v6IsMulticast g.toNat = true ∧
  g ≠ mldAllNodes ∧
  MulticastWire.v6MulticastScope g.toNat ≥ 2

/- RFC text (verbatim):
RFC 3810 6:
  The link-scope all-nodes multicast address, (FF02::1), is handled as
  a special case.  On all nodes -- that is all hosts and routers,
  including multicast routers -- listening to packets destined to the
  all-nodes multicast address, from all sources, is permanently enabled
  on all interfaces on which multicast listening is supported.
-/
/-- IPv6 multicast destinations a node accepts on an interface with joined
groups `joined`: always `FF02::1`, plus any IPv6 multicast address the node
has joined. -/
def Mld2HostFilter (joined : BitVec 128 → Prop) (dst : BitVec 128) : Prop :=
  dst = mldAllNodes ∨ (MulticastWire.v6IsMulticast dst.toNat = true ∧ joined dst)

/- RFC text (verbatim):
RFC 3810 5.2.13:
  An MLDv2 Report MUST be sent with a valid IPv6 link-local source
  address, or the unspecified address (::), if the sending interface
  has not acquired a valid link-local address yet.
-/
/-- Permitted IPv6 source addresses for a transmitted MLDv2 Report (RFC 3810
section 5.2.13): a valid link-local address or the unspecified address `::`. -/
def mldValidReportSource (src : BitVec 128) : Prop :=
  MulticastWire.v6IsLinkLocal src.toNat = true ∨ src = 0#128

/- RFC text (verbatim):
RFC 3810 3:
  The Start Listening operation is equivalent to:

     IPv6MulticastListen ( socket, interface, IPv6 multicast address,
                           EXCLUDE, {} )

RFC 3810 6:
  The link-scope all-nodes multicast address, (FF02::1), is handled as
  a special case.  On all nodes -- that is all hosts and routers,
  including multicast routers -- listening to packets destined to the
  all-nodes multicast address, from all sources, is permanently enabled
  on all interfaces on which multicast listening is supported.  No MLD
  messages are ever sent regarding neither the link-scope all-nodes
  multicast address, nor any multicast address of scope 0 (reserved) or
  1 (node-local).
-/
/-- Pure RFC MLDv2 ASM listener join transition (`INCLUDE {}` to `EXCLUDE {}`,
no table-size cap): joining a reportable IPv6 multicast address `group` adds
`group` to the interface's membership predicate `joined` without disturbing
other groups. -/
def Mld2JoinTransition (joined joined' : BitVec 128 → Prop) (group : BitVec 128) : Prop :=
  mldReportableGroup group ∧
  ∀ a, joined' a ↔ joined a ∨ a = group

/- RFC text (verbatim):
RFC 3810 3:
  and the Stop Listening operation is equivalent to:

     IPv6MulticastListen ( socket, interface, IPv6 multicast address,
                           INCLUDE, {} )

RFC 3810 6:
  No MLD messages are ever sent regarding neither the link-scope
  all-nodes multicast address, nor any multicast address of scope 0
  (reserved) or 1 (node-local).
-/
/-- Pure RFC MLDv2 ASM listener leave transition (`EXCLUDE {}` to `INCLUDE {}`,
no table-size cap): leaving a reportable IPv6 multicast address `group` removes
`group` from the interface's membership predicate `joined` without disturbing
other groups (and never transitions `FF02::1` or scopes 0 and 1). -/
def Mld2LeaveTransition (joined joined' : BitVec 128 → Prop) (group : BitVec 128) : Prop :=
  mldReportableGroup group ∧
  ∀ a, joined' a ↔ joined a ∧ a ≠ group

/- RFC text (verbatim):
RFC 3810 3:
  The Start Listening operation is equivalent to:

     IPv6MulticastListen ( socket, interface, IPv6 multicast address,
                           EXCLUDE, {} )

RFC 3810 5:
  MLDv2 is a sub-protocol of ICMPv6, that is, MLDv2 message types are a
  subset of ICMPv6 messages, and MLDv2 messages are identified in IPv6
  packets by a preceding Next Header value of 58.  All MLDv2 messages
  described in this document MUST be sent with a link-local IPv6 Source
  Address, an IPv6 Hop Limit of 1, and an IPv6 Router Alert option
  [RFC2711] in a Hop-by-Hop Options header.

RFC 3810 5.2.14:
  Version 2 Multicast Listener Reports are sent with an IP destination
  address of FF02:0:0:0:0:0:0:16, to which all MLDv2-capable multicast
  routers listen

RFC 3810 6.1:
  Old State         New State         State Change Record Sent
  ---------         ---------         ------------------------
  INCLUDE (A)       INCLUDE (B)       ALLOW (B-A), BLOCK (A-B)

  EXCLUDE (A)       EXCLUDE (B)       ALLOW (A-B), BLOCK (B-A)

  INCLUDE (A)       EXCLUDE (B)       TO_EX (B)

  EXCLUDE (A)       INCLUDE (B)       TO_IN (B)
-/
/-- State Change Report sent when joining an ASM multicast group (`INCLUDE {}`
to `EXCLUDE {}`): `CHANGE_TO_EXCLUDE_MODE` record for `group`, sent to
`FF02::16` with Hop Limit 1, Next Header 58, and a valid Report source. -/
def Mld2JoinReport
    (src dst group : BitVec 128)
    (hopLimit nextHeader : Nat)
    (m : List UInt8) : Prop :=
  mldReportableGroup group ∧
  mldValidReportSource src ∧
  dst = mldAllMldv2Routers ∧
  hopLimit = 1 ∧
  nextHeader = MulticastWire.nhIcmpv6 ∧
  Mld2SingleReportEncodes src dst
    { recordType := .changeToExclude, multicastAddress := group } m

/- RFC text (verbatim):
RFC 3810 3:
  and the Stop Listening operation is equivalent to:

     IPv6MulticastListen ( socket, interface, IPv6 multicast address,
                           INCLUDE, {} )

RFC 3810 6.1:
  Old State         New State         State Change Record Sent
  ---------         ---------         ------------------------
  INCLUDE (A)       INCLUDE (B)       ALLOW (B-A), BLOCK (A-B)

  EXCLUDE (A)       EXCLUDE (B)       ALLOW (A-B), BLOCK (B-A)

  INCLUDE (A)       EXCLUDE (B)       TO_EX (B)

  EXCLUDE (A)       INCLUDE (B)       TO_IN (B)
-/
/-- State Change Report sent when leaving an ASM multicast group (`EXCLUDE {}`
to `INCLUDE {}`): `CHANGE_TO_INCLUDE_MODE` record for `group`, sent to
`FF02::16` with Hop Limit 1, Next Header 58, and a valid Report source. -/
def Mld2LeaveReport
    (src dst group : BitVec 128)
    (hopLimit nextHeader : Nat)
    (m : List UInt8) : Prop :=
  mldReportableGroup group ∧
  mldValidReportSource src ∧
  dst = mldAllMldv2Routers ∧
  hopLimit = 1 ∧
  nextHeader = MulticastWire.nhIcmpv6 ∧
  Mld2SingleReportEncodes src dst
    { recordType := .changeToInclude, multicastAddress := group } m

/- RFC text (verbatim):
RFC 3810 5.1:
  o  A "General Query" is sent by the Querier to learn which multicast
     addresses have listeners on an attached link.  In a General Query,
     both the Multicast Address field and the Number of Sources (N)
     field are zero.
  o  A "Multicast Address Specific Query" is sent by the Querier to
     learn if a particular multicast address has any listeners on an
     attached link.  In a Multicast Address Specific Query, the
     Multicast Address field contains the multicast address of
     interest, while the Number of Sources (N) field is set to zero.

RFC 3810 5.1:
  All MLDv2 Queries MUST be sent with a valid IPv6 link-local source
  address.  If a node (router or host) receives a Query message with
  the IPv6 Source Address set to the unspecified address (::), or any
  other address that is not a valid IPv6 link-local address, it MUST
  silently discard the message and SHOULD log a warning.

RFC 3810 6.2:
  Upon reception of an MLD message that contains a Query, the node
  checks if the source address of the message is a valid link-local
  address, if the Hop Limit is set to 1, and if the Router Alert option
  is present in the Hop-By-Hop Options header of the IPv6 packet.  If
  any of these checks fails, the packet is dropped.

RFC 3810 6.3:
  The Current State Record carries the multicast address and its
  associated filter mode (MODE_IS_INCLUDE or MODE_IS_EXCLUDE) and
  source list, if any.
-/
/-- Current State Report sent in response to a valid MLDv2 Query `q` (from
link-local source `qSrc` with Hop Limit 1) on an interface with ASM memberships
`joined`: `q` is a General Query (`multicastAddress = 0`, `numSources = 0`) or
a Query for `group`, `group` is reportable and joined, and the response carries
a `MODE_IS_EXCLUDE` record to `FF02::16` with Hop Limit 1 and Next Header 58. -/
def Mld2QueryResponse
    (joined : BitVec 128 → Prop)
    (qSrc : BitVec 128)
    (qHopLimit : Nat)
    (q : Mld2Query)
    (src dst group : BitVec 128)
    (hopLimit nextHeader : Nat)
    (m : List UInt8) : Prop :=
  MulticastWire.v6IsLinkLocal qSrc.toNat = true ∧
  qHopLimit = 1 ∧
  mldReportableGroup group ∧
  joined group ∧
  ((q.multicastAddress = 0#128 ∧ q.numSources = 0#16) ∨ q.multicastAddress = group) ∧
  mldValidReportSource src ∧
  dst = mldAllMldv2Routers ∧
  hopLimit = 1 ∧
  nextHeader = MulticastWire.nhIcmpv6 ∧
  Mld2SingleReportEncodes src dst
    { recordType := .modeIsExclude, multicastAddress := group } m

/-! # Positive and Negative Machine-Checked Spec Witnesses -/

namespace MulticastWitnesses

open MulticastWire

/-! ## Kernel-fast checksum reduction helpers -/

private def foldFast (s : Nat) : Nat :=
  if s = 0 then 0 else (s - 1) % 65535 + 1

private theorem onesSum_fast (l : Wire.Bytes) :
    Wire.onesSum l = foldFast (Wire.words16 l).sum := by
  unfold Wire.onesSum foldFast
  exact Wire.foldCarries_eq _

private theorem internetChecksum_fast (l : Wire.Bytes) :
    Wire.internetChecksum l = 65535 - foldFast (Wire.words16 l).sum := by
  unfold Wire.internetChecksum
  rw [onesSum_fast]

private theorem checksumVerifies_iff_fast (b : List UInt8) :
    checksumVerifies b ↔ foldFast (Wire.words16 (toWire b)).sum = 65535 := by
  unfold checksumVerifies
  rw [onesSum_fast]

private theorem withChecksum_eq_fast (b : List UInt8) (off : Nat) :
    withChecksum b off =
      let z := overwrite b off [0, 0]
      overwrite z off (natBytes 2 (65535 - foldFast (Wire.words16 (toWire z)).sum)) := by
  dsimp only [withChecksum]
  rw [internetChecksum_fast]

/-! ## Shared concrete IGMPv2 witness values -/

/-- Test IPv4 multicast group `239.1.2.3`. -/
def v4GroupA : BitVec 32 := 0xef010203#32
/-- Second test IPv4 multicast group `239.2.2.2`. -/
def v4GroupB : BitVec 32 := 0xef020202#32
/-- Test IPv4 unicast address `192.0.2.1`. -/
def v4Unicast : BitVec 32 := 0xc0000201#32
/-- Test IPv4 Class E address `240.0.0.1`. -/
def v4ClassE : BitVec 32 := 0xf0000001#32

/-- Concrete 8-octet IGMPv2 General Query (`maxRespTime = 100`, `group = 0.0.0.0`,
checksum `0xee9b`). -/
def igmpGeneralQueryBytes : List UInt8 :=
  [0x11, 0x64, 0xee, 0x9b, 0x00, 0x00, 0x00, 0x00]

/-- Concrete 12-octet IGMPv2 V2 Report for `239.1.2.3` with non-zero Max Resp
Time (`0x55`) and 4 trailing octets `[0x01, 0x02, 0x03, 0x04]` included in the
checksum (RFC 2236 §§2.2, 2.5). -/
def igmpExtendedReportBytes : List UInt8 :=
  [0x16, 0x55, 0xf4, 0x9f, 0xef, 0x01, 0x02, 0x03, 0x01, 0x02, 0x03, 0x04]

/-- Concrete 8-octet IGMPv2 V2 Report for `239.1.2.3` (checksum `0xf8fa`). -/
def igmpV2ReportBytes : List UInt8 :=
  [0x16, 0x00, 0xf8, 0xfa, 0xef, 0x01, 0x02, 0x03]

/-- Concrete 8-octet IGMPv2 V2 Report for `239.1.2.3` with corrupted checksum. -/
def igmpV2ReportBadCsum : List UInt8 :=
  [0x16, 0x00, 0xf8, 0xf9, 0xef, 0x01, 0x02, 0x03]

/-- Concrete 8-octet IGMPv2 V2 Report with nonzero Max Resp Time (`0x10`) and
valid checksum (`0xf8ea`). -/
def igmpV2ReportNonzeroMrt : List UInt8 :=
  [0x16, 0x10, 0xf8, 0xea, 0xef, 0x01, 0x02, 0x03]

/-- Concrete 8-octet IGMPv2 Leave Group for `239.1.2.3` (checksum `0xf7fa`). -/
def igmpLeaveBytes : List UInt8 :=
  [0x17, 0x00, 0xf7, 0xfa, 0xef, 0x01, 0x02, 0x03]

/-- Concrete 8-octet unrecognized IGMP Type `0x22` with valid checksum (`0xddff`). -/
def igmpUnknownTypeBytes : List UInt8 :=
  [0x22, 0x00, 0xdd, 0xff, 0x00, 0x00, 0x00, 0x00]

/-- Concrete 7-octet truncated IGMP packet. -/
def igmpTruncatedBytes : List UInt8 :=
  [0x11, 0x64, 0xee, 0x9b, 0x00, 0x00, 0x00]

/-! ## Part 1 Witnesses: IGMPv2 (RFC 2236) -/

/-! ### 1. `Igmp2Kind` wire type recognition (RFC 2236 §2.1) -/

/-- Positive witness: all four RFC 2236 §2.1 message types roundtrip via
`wireType` and `ofWireType`. -/
theorem igmp2Kind_pos_roundtrip :
    Igmp2Kind.ofWireType (Igmp2Kind.wireType .query) = some .query ∧
    Igmp2Kind.ofWireType (Igmp2Kind.wireType .v1Report) = some .v1Report ∧
    Igmp2Kind.ofWireType (Igmp2Kind.wireType .v2Report) = some .v2Report ∧
    Igmp2Kind.ofWireType (Igmp2Kind.wireType .leave) = some .leave := by
  decide

/-- Negative witness: unrecognized Type `0x22` returns `none` (silently
ignored per RFC 2236 §2.1). -/
theorem igmp2Kind_neg_unrecognized :
    Igmp2Kind.ofWireType 0x22 = none := by
  decide

/-! ### 2. IGMPv2 Internet checksum (RFC 2236 §2.3) -/

/-- Positive witness: valid 8-octet IGMPv2 V2 Report passes checksum verification. -/
theorem igmp2Checksum_pos_valid :
    checksumVerifies igmpV2ReportBytes := by
  rw [checksumVerifies_iff_fast]
  decide

/-- Negative witness: 1-bit corruption in IGMPv2 checksum fails verification. -/
theorem igmp2Checksum_neg_corrupted :
    ¬ checksumVerifies igmpV2ReportBadCsum := by
  rw [checksumVerifies_iff_fast]
  decide

/-! ### 3. `Igmp2Valid` (RFC 2236 §§2.1, 2.3, 2.5, 6) -/

/-- Positive witness: valid 8-octet IGMPv2 General Query satisfies `Igmp2Valid`. -/
theorem igmp2Valid_pos_general_query :
    Igmp2Valid igmpGeneralQueryBytes := by
  unfold Igmp2Valid
  rw [checksumVerifies_iff_fast]
  decide

/-- Positive witness: valid 12-octet IGMPv2 packet with checksum over all 12
octets satisfies `Igmp2Valid` (RFC 2236 §2.5). -/
theorem igmp2Valid_pos_trailing_octets :
    Igmp2Valid igmpExtendedReportBytes := by
  unfold Igmp2Valid
  rw [checksumVerifies_iff_fast]
  decide

/-- Negative witness: truncated 7-octet IGMP packet fails `Igmp2Valid`. -/
theorem igmp2Valid_neg_truncated :
    ¬ Igmp2Valid igmpTruncatedBytes := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: corrupted checksum fails `Igmp2Valid`. -/
theorem igmp2Valid_neg_bad_checksum :
    ¬ Igmp2Valid igmpV2ReportBadCsum := by
  intro h
  exact igmp2Checksum_neg_corrupted h.2.1

/-- Negative witness: unrecognized Type `0x22` fails `Igmp2Valid` even with a
valid checksum. -/
theorem igmp2Valid_neg_unrecognized_type :
    ¬ Igmp2Valid igmpUnknownTypeBytes := by
  intro h
  exact absurd h.2.2 (by decide)

/-! ### 4. `Igmp2Meaning` (RFC 2236 §§2.2, 2.4, 2.5) -/

/-- Positive witness: General Query decodes `kind = .query`, `maxRespTime = 100`,
`group = 0`. -/
theorem igmp2Meaning_pos_general_query :
    Igmp2Meaning igmpGeneralQueryBytes =
      some { kind := .query, maxRespTime := 100#8, group := 0#32 } := by
  decide

/-- Positive witness: 12-octet V2 Report with nonzero Max Resp Time decodes with
`maxRespTime = 0` and ignores octets past byte 8 (RFC 2236 §§2.2, 2.5). -/
theorem igmp2Meaning_pos_ignores_mrt_and_trailing :
    Igmp2Meaning igmpExtendedReportBytes =
      some { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA } := by
  decide

/-- Negative witness: truncated 7-octet packet decodes to `none`. -/
theorem igmp2Meaning_neg_truncated :
    Igmp2Meaning igmpTruncatedBytes = none := by
  decide

/-- Negative witness: unrecognized Type `0x22` decodes to `none`. -/
theorem igmp2Meaning_neg_unrecognized_type :
    Igmp2Meaning igmpUnknownTypeBytes = none := by
  decide

/-! ### 5. `Igmp2Encodes` (RFC 2236 §§2.2, 2.3) -/

/-- Positive witness: exact 8-octet V2 Report satisfies `Igmp2Encodes`. -/
theorem igmp2Encodes_pos_v2_report :
    Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA }
      igmpV2ReportBytes := by
  refine ⟨by decide, ?_, by decide, ?_, by intro _; decide⟩
  · unfold Igmp2Valid
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Negative witness: non-Query V2 Report with nonzero Max Resp Time fails
`Igmp2Encodes` (sender MUST zero it, RFC 2236 §2.2). -/
theorem igmp2Encodes_neg_nonzero_mrt :
    ¬ Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA }
      igmpV2ReportNonzeroMrt := by
  intro h
  have hzero := h.2.2.2.2 (by decide)
  exact absurd hzero (by decide)

/-- Negative witness: 12-octet report with trailing bytes fails `Igmp2Encodes`. -/
theorem igmp2Encodes_neg_wrong_length :
    ¬ Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA }
      igmpExtendedReportBytes := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: report with corrupted checksum fails `Igmp2Encodes`. -/
theorem igmp2Encodes_neg_bad_checksum :
    ¬ Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := v4GroupA }
      igmpV2ReportBadCsum := by
  intro h
  exact igmp2Valid_neg_bad_checksum h.2.1

/-! ### 6. `igmpReportableGroup` (RFC 2236 §§2.4, 6) -/

/-- Positive witness: `239.1.2.3` is a valid reportable IPv4 multicast group. -/
theorem igmpReportableGroup_pos_classD :
    igmpReportableGroup v4GroupA := by
  unfold igmpReportableGroup v4IsMulticast igmpAllSystems v4GroupA
  decide

/-- Negative witness: `224.0.0.1` (all-systems) is NOT reportable (RFC 2236 §6). -/
theorem igmpReportableGroup_neg_all_systems :
    ¬ igmpReportableGroup igmpAllSystems := by
  intro h
  exact h.2 rfl

/-- Negative witness: unicast `192.0.2.1` is NOT a reportable multicast group. -/
theorem igmpReportableGroup_neg_unicast :
    ¬ igmpReportableGroup v4Unicast := by
  unfold igmpReportableGroup v4IsMulticast v4Unicast
  decide

/-- Negative witness: Class E `240.0.0.1` is NOT a reportable multicast group. -/
theorem igmpReportableGroup_neg_classE :
    ¬ igmpReportableGroup v4ClassE := by
  unfold igmpReportableGroup v4IsMulticast v4ClassE
  decide

/-! ### 7. `Igmp2HostFilter` (RFC 2236 §6) -/

/-- Positive witness: `224.0.0.1` is always accepted even with empty memberships. -/
theorem igmp2HostFilter_pos_all_systems :
    Igmp2HostFilter (fun _ => False) igmpAllSystems :=
  Or.inl rfl

/-- Positive witness: joined Class D group `239.1.2.3` is accepted. -/
theorem igmp2HostFilter_pos_joined_group :
    Igmp2HostFilter (fun g => g = v4GroupA) v4GroupA :=
  Or.inr ⟨igmpReportableGroup_pos_classD.1, rfl⟩

/-- Negative witness: unjoined Class D group `239.2.2.2` is rejected. -/
theorem igmp2HostFilter_neg_unjoined_group :
    ¬ Igmp2HostFilter (fun g => g = v4GroupA) v4GroupB := by
  rintro (h | ⟨_, h⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Negative witness: unicast `192.0.2.1` is rejected even if in `joined`. -/
theorem igmp2HostFilter_neg_unicast :
    ¬ Igmp2HostFilter (fun _ => True) v4Unicast := by
  rintro (h | ⟨hm, _⟩)
  · exact absurd h (by decide)
  · exact absurd hm (by unfold v4IsMulticast v4Unicast; decide)

/-! ### 8. `Igmp2JoinTransition` and `Igmp2LeaveTransition` (RFC 2236 §§3, 6) -/

/-- Positive witness: joining `239.1.2.3` transitions `{}` to `{239.1.2.3}`. -/
theorem igmp2JoinTransition_pos :
    Igmp2JoinTransition (fun _ => False) (fun g => g = v4GroupA) v4GroupA := by
  refine ⟨igmpReportableGroup_pos_classD, fun a => ?_⟩
  simp

/-- Negative witness: `224.0.0.1` never transitions on join (RFC 2236 §6). -/
theorem igmp2JoinTransition_neg_all_systems :
    ¬ Igmp2JoinTransition (fun _ => False) (fun g => g = igmpAllSystems) igmpAllSystems := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.1

/-- Negative witness: unicast address cannot be joined via IGMPv2. -/
theorem igmp2JoinTransition_neg_unicast :
    ¬ Igmp2JoinTransition (fun _ => False) (fun g => g = v4Unicast) v4Unicast := by
  intro h
  exact igmpReportableGroup_neg_unicast h.1

/-- Positive witness: leaving `239.1.2.3` transitions `{239.1.2.3, 239.2.2.2}`
to `{239.2.2.2}` without removing `239.2.2.2`. -/
theorem igmp2LeaveTransition_pos :
    Igmp2LeaveTransition
      (fun g => g = v4GroupA ∨ g = v4GroupB)
      (fun g => g = v4GroupB)
      v4GroupA := by
  refine ⟨igmpReportableGroup_pos_classD, fun a => ?_⟩
  constructor
  · intro ha
    refine ⟨Or.inr ha, ?_⟩
    rw [ha]
    decide
  · rintro ⟨ha | hb, hne⟩
    · exact absurd ha hne
    · exact hb

/-- Negative witness: `224.0.0.1` can never be left (RFC 2236 §6). -/
theorem igmp2LeaveTransition_neg_all_systems :
    ¬ Igmp2LeaveTransition (fun g => g = igmpAllSystems) (fun _ => False) igmpAllSystems := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.1

/-- Negative witness: leave transition fails if the left group remains in `joined'`. -/
theorem igmp2LeaveTransition_neg_not_removed :
    ¬ Igmp2LeaveTransition (fun g => g = v4GroupA) (fun g => g = v4GroupA) v4GroupA := by
  intro h
  have := (h.2 v4GroupA).mp rfl
  exact this.2 rfl

/-! ### 9. `Igmp2JoinReport` (RFC 2236 §§2, 3, 6) -/

/-- Positive witness: unsolicited V2 Report for `239.1.2.3` sent to `239.1.2.3`
with TTL 1 and protocol 2 satisfies `Igmp2JoinReport`. -/
theorem igmp2JoinReport_pos :
    Igmp2JoinReport v4GroupA v4GroupA 1 2 igmpV2ReportBytes :=
  ⟨igmpReportableGroup_pos_classD, rfl, rfl, rfl, igmp2Encodes_pos_v2_report⟩

/-- Negative witness: IP TTL 64 (`≠ 1`) fails `Igmp2JoinReport` (RFC 2236 §2). -/
theorem igmp2JoinReport_neg_bad_ttl :
    ¬ Igmp2JoinReport v4GroupA v4GroupA 64 2 igmpV2ReportBytes := by
  intro h
  exact absurd h.2.2.1 (by decide)

/-- Negative witness: destination `224.0.0.2` (`≠ group`) fails `Igmp2JoinReport`. -/
theorem igmp2JoinReport_neg_wrong_dst :
    ¬ Igmp2JoinReport v4GroupA igmpAllRouters 1 2 igmpV2ReportBytes := by
  intro h
  exact absurd h.2.1 (by decide)

/-- Negative witness: never send a Join Report for `224.0.0.1` (RFC 2236 §6). -/
theorem igmp2JoinReport_neg_all_systems :
    ¬ Igmp2JoinReport igmpAllSystems igmpAllSystems 1 2 igmpV2ReportBytes := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.1

/-! ### 10. `Igmp2LeaveMessage` (RFC 2236 §§2, 3, 6) -/

/-- Positive witness: Leave Group for `239.1.2.3` sent to `224.0.0.2` with
TTL 1 and protocol 2 satisfies `Igmp2LeaveMessage`. -/
theorem igmp2LeaveMessage_pos :
    Igmp2LeaveMessage v4GroupA igmpAllRouters 1 2 igmpLeaveBytes := by
  refine ⟨igmpReportableGroup_pos_classD, rfl, rfl, rfl,
    ⟨by decide, ?_, by decide, ?_, by intro _; decide⟩⟩
  · unfold Igmp2Valid
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Negative witness: Leave Group addressed to `group` instead of `224.0.0.2`
fails `Igmp2LeaveMessage` (RFC 2236 §§3, 6). -/
theorem igmp2LeaveMessage_neg_wrong_dst :
    ¬ Igmp2LeaveMessage v4GroupA v4GroupA 1 2 igmpLeaveBytes := by
  intro h
  exact absurd h.2.1 (by decide)

/-- Negative witness: Leave Group for `224.0.0.1` fails `Igmp2LeaveMessage`. -/
theorem igmp2LeaveMessage_neg_all_systems :
    ¬ Igmp2LeaveMessage igmpAllSystems igmpAllRouters 1 2 igmpLeaveBytes := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.1

/-! ### 11. `Igmp2QueryResponse` (RFC 2236 §§3, 6) -/

def igmpGenQueryMsg : Igmp2Message :=
  { kind := .query, maxRespTime := 100#8, group := 0#32 }

def igmpGroupQueryMsgA : Igmp2Message :=
  { kind := .query, maxRespTime := 10#8, group := v4GroupA }

def igmpGroupQueryMsgB : Igmp2Message :=
  { kind := .query, maxRespTime := 10#8, group := v4GroupB }

/-- Positive witness: V2 Report for joined group `239.1.2.3` in response to a
General Query satisfies `Igmp2QueryResponse`. -/
theorem igmp2QueryResponse_pos_general :
    Igmp2QueryResponse (fun g => g = v4GroupA) igmpGenQueryMsg
      v4GroupA v4GroupA 1 2 igmpV2ReportBytes :=
  ⟨rfl, igmpReportableGroup_pos_classD, rfl, Or.inl rfl, rfl, rfl, rfl,
    igmp2Encodes_pos_v2_report⟩

/-- Positive witness: V2 Report for joined group `239.1.2.3` in response to a
Group-Specific Query for `239.1.2.3` satisfies `Igmp2QueryResponse`. -/
theorem igmp2QueryResponse_pos_group_specific :
    Igmp2QueryResponse (fun g => g = v4GroupA) igmpGroupQueryMsgA
      v4GroupA v4GroupA 1 2 igmpV2ReportBytes :=
  ⟨rfl, igmpReportableGroup_pos_classD, rfl, Or.inr rfl, rfl, rfl, rfl,
    igmp2Encodes_pos_v2_report⟩

/-- Negative witness: Group-Specific Query for `239.2.2.2` does not justify
responding for `239.1.2.3`. -/
theorem igmp2QueryResponse_neg_other_group_query :
    ¬ Igmp2QueryResponse (fun g => g = v4GroupA) igmpGroupQueryMsgB
      v4GroupA v4GroupA 1 2 igmpV2ReportBytes := by
  intro h
  rcases h.2.2.2.1 with h0 | heq
  · exact absurd h0 (by decide)
  · exact absurd heq (by decide)

/-- Negative witness: Non-Member ignores Queries (unjoined group fails
`Igmp2QueryResponse`, RFC 2236 §6). -/
theorem igmp2QueryResponse_neg_not_joined :
    ¬ Igmp2QueryResponse (fun _ => False) igmpGenQueryMsg
      v4GroupA v4GroupA 1 2 igmpV2ReportBytes := by
  intro h
  exact h.2.2.1

/-- Negative witness: never report `224.0.0.1` in response to a Query
(RFC 2236 §§3, 6). -/
theorem igmp2QueryResponse_neg_all_systems :
    ¬ Igmp2QueryResponse (fun _ => True) igmpGenQueryMsg
      igmpAllSystems igmpAllSystems 1 2 igmpV2ReportBytes := by
  intro h
  exact igmpReportableGroup_neg_all_systems h.2.1

/-! ## Shared concrete MLDv2 witness values -/

/-- Link-local host source `fe80::1`. -/
def v6LinkLocalHost : BitVec 128 := 0xfe800000000000000000000000000001#128
/-- Link-local router source `fe80::2`. -/
def v6LinkLocalRouter : BitVec 128 := 0xfe800000000000000000000000000002#128
/-- Global unicast address `2001:db8::1`. -/
def v6GlobalUnicast : BitVec 128 := 0x20010db8000000000000000000000001#128
/-- Reportable link-local multicast group `ff02::1234`. -/
def v6GroupA : BitVec 128 := 0xff020000000000000000000000001234#128
/-- Reportable global multicast group `ff0e::1`. -/
def v6GroupB : BitVec 128 := 0xff0e0000000000000000000000000001#128
/-- Reserved scope-0 multicast address `ff00::1`. -/
def v6Scope0Group : BitVec 128 := 0xff000000000000000000000000000001#128
/-- Interface-local scope-1 multicast address `ff01::1`. -/
def v6Scope1Group : BitVec 128 := 0xff010000000000000000000000000001#128

/-- Valid 28-octet MLDv2 General Query (`maxRespCode = 10000`, `::`, `N = 0`)
from `fe80::2` to `ff02::1` (checksum `0x5695`). -/
def mldGenQueryBytes : List UInt8 :=
  [0x82, 0x00, 0x56, 0x95, 0x27, 0x10, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x02, 0x7d, 0x00, 0x00]

/-- Valid 32-octet MLDv2 General Query with 4 trailing octets covered by the
checksum (RFC 3810 §5.1.12, checksum `0xdef7`). -/
def mldGenQueryTrailingBytes : List UInt8 :=
  [0x82, 0x00, 0xde, 0xf7, 0x27, 0x10, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x02, 0x7d, 0x00, 0x00, 0xaa, 0xbb, 0xcc, 0xdd]

/-- Invalid 28-octet MLDv2 Query declaring `N = 1` source without the 16 source
octets. -/
def mldQueryMissingSrcBytes : List UInt8 :=
  [0x82, 0x00, 0x56, 0x94, 0x27, 0x10, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x02, 0x7d, 0x00, 0x01]

/-- Valid 28-octet MLDv2 `CHANGE_TO_EXCLUDE_MODE` Report for `ff02::1234` from
`fe80::1` to `ff02::16` (checksum `0x5dd6`). -/
def mldJoinReportBytes : List UInt8 :=
  [0x8f, 0x00, 0x5d, 0xd6, 0x00, 0x00, 0x00, 0x01,
   0x04, 0x00, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- Valid 28-octet MLDv2 `CHANGE_TO_EXCLUDE_MODE` Report for `ff02::1234` from
unspecified `::` to `ff02::16` (RFC 3810 §5.2.13, checksum `0x5c58`). -/
def mldJoinReportUnspecBytes : List UInt8 :=
  [0x8f, 0x00, 0x5c, 0x58, 0x00, 0x00, 0x00, 0x01,
   0x04, 0x00, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- Valid 28-octet MLDv2 `CHANGE_TO_INCLUDE_MODE` Report for `ff02::1234` from
`fe80::1` to `ff02::16` (checksum `0x5ed6`). -/
def mldLeaveReportBytes : List UInt8 :=
  [0x8f, 0x00, 0x5e, 0xd6, 0x00, 0x00, 0x00, 0x01,
   0x03, 0x00, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- Valid 28-octet MLDv2 `MODE_IS_EXCLUDE` Report for `ff02::1234` from
`fe80::1` to `ff02::16` (checksum `0x5fd6`). -/
def mldQueryRespBytes : List UInt8 :=
  [0x8f, 0x00, 0x5f, 0xd6, 0x00, 0x00, 0x00, 0x01,
   0x02, 0x00, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- 28-octet MLDv2 Report with nonzero Reserved byte (`resv1 = 1`) and valid
checksum (`0x5dd5`). -/
def mldReportNonzeroResvBytes : List UInt8 :=
  [0x8f, 0x01, 0x5d, 0xd5, 0x00, 0x00, 0x00, 0x01,
   0x04, 0x00, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- 32-octet MLDv2 Report with `Aux Data Len = 1` (4 bytes of aux data,
checksum `0xc033`). -/
def mldReportWithAuxBytes : List UInt8 :=
  [0x8f, 0x00, 0xc0, 0x33, 0x00, 0x00, 0x00, 0x01,
   0x04, 0x01, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34,
   0xde, 0xad, 0xbe, 0xef]

/-- 28-octet MLDv2 Report with `Aux Data Len = 1` but missing the 4 aux bytes. -/
def mldReportTruncAuxBytes : List UInt8 :=
  [0x8f, 0x00, 0x5d, 0xd5, 0x00, 0x00, 0x00, 0x01,
   0x04, 0x01, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- 28-octet MLDv2 Report with `Nr of Mcast Address Records = 0`. -/
def mldReportZeroRecsBytes : List UInt8 :=
  [0x8f, 0x00, 0x5d, 0xd7, 0x00, 0x00, 0x00, 0x00,
   0x04, 0x00, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- 28-octet MLDv2 Report with unrecognized Record Type `9`. -/
def mldReportUnknownRecTypeBytes : List UInt8 :=
  [0x8f, 0x00, 0x58, 0xd6, 0x00, 0x00, 0x00, 0x01,
   0x09, 0x00, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- 28-octet MLDv2 Report with corrupted checksum byte (`0x5dd7` instead of `0x5dd6`). -/
def mldJoinReportBadCsum : List UInt8 :=
  [0x8f, 0x00, 0x5d, 0xd7, 0x00, 0x00, 0x00, 0x01,
   0x04, 0x00, 0x00, 0x00,
   0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x34]

/-- 28-octet MLDv2 General Query with corrupted checksum byte (`0x5696` instead of `0x5695`). -/
def mldGenQueryBadCsum : List UInt8 :=
  [0x82, 0x00, 0x56, 0x96, 0x27, 0x10, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x02, 0x7d, 0x00, 0x00]

/-! ## Part 2 Witnesses: MLDv2 (RFC 3810) -/

/-! ### 12. `Mld2RecordType` wire type recognition (RFC 3810 §5.2.12) -/

/-- Positive witness: all six RFC 3810 §5.2.12 Record Types roundtrip cleanly. -/
theorem mld2RecordType_pos_roundtrip :
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .modeIsInclude) = some .modeIsInclude ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .modeIsExclude) = some .modeIsExclude ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .changeToInclude) = some .changeToInclude ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .changeToExclude) = some .changeToExclude ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .allowNewSources) = some .allowNewSources ∧
    Mld2RecordType.ofWireType (Mld2RecordType.wireType .blockOldSources) = some .blockOldSources := by
  decide

/-- Negative witness: unrecognized Record Types `0` and `7` return `none`
(silently ignored per RFC 3810 §5.2.12). -/
theorem mld2RecordType_neg_unrecognized :
    Mld2RecordType.ofWireType 0 = none ∧ Mld2RecordType.ofWireType 7 = none := by
  decide

/-! ### 13. `mldMaxResponseDelayMs` (RFC 3810 §5.1.3) -/

/-- Positive witness: linear range (`< 32768`) returns code directly, and
floating-point range (`≥ 32768`) evaluates `(mant | 0x1000) << (exp + 3)`. -/
theorem mldMaxResponseDelayMs_pos :
    mldMaxResponseDelayMs 10000 = 10000 ∧
    mldMaxResponseDelayMs 0x8000 = 32768 ∧
    mldMaxResponseDelayMs 0x9001 = 65552 := by
  decide

/-- Negative witness: floating-point code `0x9001` does not equal raw `0x9001`. -/
theorem mldMaxResponseDelayMs_neg_not_raw_when_high_bit :
    mldMaxResponseDelayMs 0x9001 ≠ 0x9001 := by
  decide

/-! ### 14. MLDv2 ICMPv6 pseudo-header checksum (RFC 3810 §§5.1.2, 5.2.2) -/

/-- Positive witness: valid MLDv2 Report verifies against its `(fe80::1, ff02::16)`
ICMPv6 pseudo-header. -/
theorem mld2Checksum_pos_valid :
    icmp6ChecksumVerifies v6LinkLocalHost mldAllMldv2Routers mldJoinReportBytes := by
  unfold icmp6ChecksumVerifies
  rw [checksumVerifies_iff_fast]
  decide

/-- Negative witness: changing the pseudo-header destination from `ff02::16` to
`ff02::1` invalidates the ICMPv6 checksum. -/
theorem mld2Checksum_neg_wrong_pseudo_dst :
    ¬ icmp6ChecksumVerifies v6LinkLocalHost mldAllNodes mldJoinReportBytes := by
  unfold icmp6ChecksumVerifies
  rw [checksumVerifies_iff_fast]
  decide

/-! ### 15. `Mld2QueryValid` (RFC 3810 §§5.1, 5.1.2, 5.1.10, 5.1.12) -/

/-- Positive witness: valid 28-octet MLDv2 General Query satisfies `Mld2QueryValid`. -/
theorem mld2QueryValid_pos_general :
    Mld2QueryValid v6LinkLocalRouter mldAllNodes mldGenQueryBytes := by
  unfold Mld2QueryValid icmp6ChecksumVerifies
  rw [checksumVerifies_iff_fast]
  decide

/-- Positive witness: valid 32-octet MLDv2 Query with 4 trailing octets covered
by the checksum satisfies `Mld2QueryValid` (RFC 3810 §5.1.12). -/
theorem mld2QueryValid_pos_trailing_octets :
    Mld2QueryValid v6LinkLocalRouter mldAllNodes mldGenQueryTrailingBytes := by
  unfold Mld2QueryValid icmp6ChecksumVerifies
  rw [checksumVerifies_iff_fast]
  decide

/-- Negative witness: truncated 27-octet packet fails `Mld2QueryValid`. -/
theorem mld2QueryValid_neg_truncated :
    ¬ Mld2QueryValid v6LinkLocalRouter mldAllNodes (mldGenQueryBytes.take 27) := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: 28-octet Query claiming `N = 1` source (needs 44 octets)
fails `Mld2QueryValid`. -/
theorem mld2QueryValid_neg_missing_sources :
    ¬ Mld2QueryValid v6LinkLocalRouter mldAllNodes mldQueryMissingSrcBytes := by
  intro h
  exact absurd h.2.2.2 (by decide)

/-- Negative witness: Type 143 (Report) fails `Mld2QueryValid` (requires Type 130). -/
theorem mld2QueryValid_neg_wrong_type :
    ¬ Mld2QueryValid v6LinkLocalHost mldAllMldv2Routers mldJoinReportBytes := by
  intro h
  exact absurd h.2.2.1 (by decide)

/-- Negative witness: corrupted checksum fails `Mld2QueryValid`. -/
theorem mld2QueryValid_neg_bad_checksum :
    ¬ Mld2QueryValid v6LinkLocalRouter mldAllNodes mldGenQueryBadCsum := by
  intro h
  have hc := h.2.1
  unfold icmp6ChecksumVerifies at hc
  rw [checksumVerifies_iff_fast] at hc
  exact absurd hc (by decide)

/-! ### 16. `Mld2QueryMeaning` (RFC 3810 §5.1) -/

/-- Positive witness: General Query decodes `maxRespCode = 10000`,
`multicastAddress = 0`, `numSources = 0`. -/
theorem mld2QueryMeaning_pos_general :
    Mld2QueryMeaning mldGenQueryBytes =
      some { maxRespCode := 10000#16, multicastAddress := 0#128, numSources := 0#16 } := by
  decide

/-- Negative witness: Type 143 packet decodes to `none` as a Query. -/
theorem mld2QueryMeaning_neg_wrong_type :
    Mld2QueryMeaning mldJoinReportBytes = none := by
  decide

/-- Negative witness: Query with `N = 1` and only 28 octets decodes to `none`. -/
theorem mld2QueryMeaning_neg_missing_sources :
    Mld2QueryMeaning mldQueryMissingSrcBytes = none := by
  decide

/-! ### 17. `Mld2ReportValid` (RFC 3810 §§5.2, 5.2.2, 5.2.11) -/

/-- Positive witness: valid 28-octet MLDv2 Report satisfies `Mld2ReportValid`. -/
theorem mld2ReportValid_pos :
    Mld2ReportValid v6LinkLocalHost mldAllMldv2Routers mldJoinReportBytes :=
  ⟨by decide, mld2Checksum_pos_valid, by decide⟩

/-- Negative witness: truncated 7-octet packet fails `Mld2ReportValid`. -/
theorem mld2ReportValid_neg_truncated :
    ¬ Mld2ReportValid v6LinkLocalHost mldAllMldv2Routers (mldJoinReportBytes.take 7) := by
  intro h
  exact absurd h.1 (by decide)

/-- Negative witness: Type 130 (Query) fails `Mld2ReportValid`. -/
theorem mld2ReportValid_neg_wrong_type :
    ¬ Mld2ReportValid v6LinkLocalRouter mldAllNodes mldGenQueryBytes := by
  intro h
  exact absurd h.2.2 (by decide)

/-- Negative witness: corrupted checksum fails `Mld2ReportValid`. -/
theorem mld2ReportValid_neg_bad_checksum :
    ¬ Mld2ReportValid v6LinkLocalHost mldAllMldv2Routers mldJoinReportBadCsum := by
  intro h
  have hc := h.2.1
  unfold icmp6ChecksumVerifies at hc
  rw [checksumVerifies_iff_fast] at hc
  exact absurd hc (by decide)

/-! ### 18. `Mld2SingleReportMeaning` (RFC 3810 §§5.2, 5.2.10, 5.2.12) -/

/-- Positive witness: valid 28-octet single-record Report decodes
`CHANGE_TO_EXCLUDE_MODE` for `ff02::1234`. -/
theorem mld2SingleReportMeaning_pos :
    Mld2SingleReportMeaning mldJoinReportBytes =
      some { recordType := .changeToExclude, multicastAddress := v6GroupA } := by
  decide

/-- Positive witness: received 32-octet Report with `Aux Data Len = 1` ignores
auxiliary data and decodes the record (RFC 3810 §5.2.10). -/
theorem mld2SingleReportMeaning_pos_ignores_aux :
    Mld2SingleReportMeaning mldReportWithAuxBytes =
      some { recordType := .changeToExclude, multicastAddress := v6GroupA } := by
  decide

/-- Negative witness: Report with `Nr of Mcast Address Records = 0` decodes to `none`. -/
theorem mld2SingleReportMeaning_neg_zero_records :
    Mld2SingleReportMeaning mldReportZeroRecsBytes = none := by
  decide

/-- Negative witness: Report with unrecognized Record Type `9` decodes to `none`
(RFC 3810 §5.2.12). -/
theorem mld2SingleReportMeaning_neg_unknown_record_type :
    Mld2SingleReportMeaning mldReportUnknownRecTypeBytes = none := by
  decide

/-- Negative witness: Report declaring `Aux Data Len = 1` without the 4 aux
octets decodes to `none`. -/
theorem mld2SingleReportMeaning_neg_truncated_aux :
    Mld2SingleReportMeaning mldReportTruncAuxBytes = none := by
  decide

/-! ### 19. `Mld2SingleReportEncodes` (RFC 3810 §§5.2.1, 5.2.2, 5.2.10, 5.2.11) -/

/-- Positive witness: exact 28-octet `CHANGE_TO_EXCLUDE_MODE` Report satisfies
`Mld2SingleReportEncodes`. -/
theorem mld2SingleReportEncodes_pos_join :
    Mld2SingleReportEncodes v6LinkLocalHost mldAllMldv2Routers
      { recordType := .changeToExclude, multicastAddress := v6GroupA }
      mldJoinReportBytes := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, mld2Checksum_pos_valid, ?_⟩
  rw [withChecksum_eq_fast]
  decide

/-- Negative witness: nonzero Reserved byte fails `Mld2SingleReportEncodes`
(RFC 3810 §5.2.1). -/
theorem mld2SingleReportEncodes_neg_nonzero_reserved :
    ¬ Mld2SingleReportEncodes v6LinkLocalHost mldAllMldv2Routers
      { recordType := .changeToExclude, multicastAddress := v6GroupA }
      mldReportNonzeroResvBytes := by
  intro h
  exact absurd h.2.2.1 (by decide)

/-- Negative witness: nonzero `Aux Data Len` fails `Mld2SingleReportEncodes`
(RFC 3810 §5.2.10: MUST set Aux Data Len to zero on transmit). -/
theorem mld2SingleReportEncodes_neg_nonzero_aux :
    ¬ Mld2SingleReportEncodes v6LinkLocalHost mldAllMldv2Routers
      { recordType := .changeToExclude, multicastAddress := v6GroupA }
      mldReportTruncAuxBytes := by
  intro h
  exact absurd h.2.2.2.2.2.2.1 (by decide)

/-- Negative witness: wrong pseudo-header destination fails
`Mld2SingleReportEncodes` (RFC 3810 §5.2.2). -/
theorem mld2SingleReportEncodes_neg_wrong_dst_checksum :
    ¬ Mld2SingleReportEncodes v6LinkLocalHost mldAllNodes
      { recordType := .changeToExclude, multicastAddress := v6GroupA }
      mldJoinReportBytes := by
  intro h
  exact mld2Checksum_neg_wrong_pseudo_dst h.2.2.2.2.2.2.2.2.2.1

/-! ### 20. `mldReportableGroup` (RFC 3810 §6) -/

/-- Positive witness: `ff02::1234` (link-local scope 2, not `ff02::1`) and
`ff0e::1` (global scope 14) are reportable IPv6 multicast groups. -/
theorem mldReportableGroup_pos :
    mldReportableGroup v6GroupA ∧ mldReportableGroup v6GroupB := by
  unfold mldReportableGroup v6IsMulticast v6MulticastScope mldAllNodes v6GroupA v6GroupB
  decide

/-- Negative witness: `ff02::1` (`mldAllNodes`) is NOT reportable (RFC 3810 §6). -/
theorem mldReportableGroup_neg_all_nodes :
    ¬ mldReportableGroup mldAllNodes := by
  intro h
  exact h.2.1 rfl

/-- Negative witness: scope-0 reserved multicast `ff00::1` is NOT reportable. -/
theorem mldReportableGroup_neg_scope0 :
    ¬ mldReportableGroup v6Scope0Group := by
  unfold mldReportableGroup v6MulticastScope v6Scope0Group
  decide

/-- Negative witness: scope-1 interface-local multicast `ff01::1` is NOT reportable. -/
theorem mldReportableGroup_neg_scope1 :
    ¬ mldReportableGroup v6Scope1Group := by
  unfold mldReportableGroup v6MulticastScope v6Scope1Group
  decide

/-- Negative witness: global unicast `2001:db8::1` is NOT reportable. -/
theorem mldReportableGroup_neg_unicast :
    ¬ mldReportableGroup v6GlobalUnicast := by
  unfold mldReportableGroup v6IsMulticast v6GlobalUnicast
  decide

/-! ### 21. `Mld2HostFilter` (RFC 3810 §6) -/

/-- Positive witness: `ff02::1` is permanently accepted even with empty memberships. -/
theorem mld2HostFilter_pos_all_nodes :
    Mld2HostFilter (fun _ => False) mldAllNodes :=
  Or.inl rfl

/-- Positive witness: joined IPv6 multicast group `ff02::1234` is accepted. -/
theorem mld2HostFilter_pos_joined_group :
    Mld2HostFilter (fun g => g = v6GroupA) v6GroupA :=
  Or.inr ⟨mldReportableGroup_pos.1.1, rfl⟩

/-- Negative witness: unjoined IPv6 multicast group `ff0e::1` is rejected. -/
theorem mld2HostFilter_neg_unjoined_group :
    ¬ Mld2HostFilter (fun g => g = v6GroupA) v6GroupB := by
  rintro (h | ⟨_, h⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Negative witness: unicast `2001:db8::1` is rejected even if in `joined`. -/
theorem mld2HostFilter_neg_unicast :
    ¬ Mld2HostFilter (fun _ => True) v6GlobalUnicast := by
  rintro (h | ⟨hm, _⟩)
  · exact absurd h (by decide)
  · exact absurd hm (by unfold v6IsMulticast v6GlobalUnicast; decide)

/-! ### 22. `mldValidReportSource` (RFC 3810 §5.2.13) -/

/-- Positive witness: link-local `fe80::1` and unspecified `::` are both valid
MLDv2 Report source addresses (RFC 3810 §5.2.13). -/
theorem mldValidReportSource_pos :
    mldValidReportSource v6LinkLocalHost ∧ mldValidReportSource 0#128 := by
  unfold mldValidReportSource v6IsLinkLocal v6LinkLocalHost
  decide

/-- Negative witness: global unicast `2001:db8::1` is NOT a valid MLDv2 Report
source address (RFC 3810 §5.2.13). -/
theorem mldValidReportSource_neg_global_unicast :
    ¬ mldValidReportSource v6GlobalUnicast := by
  unfold mldValidReportSource v6IsLinkLocal v6GlobalUnicast
  decide

/-! ### 23. `Mld2JoinTransition` and `Mld2LeaveTransition` (RFC 3810 §§3, 6) -/

/-- Positive witness: joining `ff02::1234` transitions `{}` to `{ff02::1234}`. -/
theorem mld2JoinTransition_pos :
    Mld2JoinTransition (fun _ => False) (fun g => g = v6GroupA) v6GroupA := by
  refine ⟨mldReportableGroup_pos.1, fun a => ?_⟩
  simp

/-- Negative witness: `ff02::1` fails `Mld2JoinTransition` (permanently enabled,
no MLD state-change report). -/
theorem mld2JoinTransition_neg_all_nodes :
    ¬ Mld2JoinTransition (fun _ => False) (fun g => g = mldAllNodes) mldAllNodes := by
  intro h
  exact mldReportableGroup_neg_all_nodes h.1

/-- Negative witness: scope-1 `ff01::1` fails `Mld2JoinTransition` (RFC 3810 §6). -/
theorem mld2JoinTransition_neg_scope1 :
    ¬ Mld2JoinTransition (fun _ => False) (fun g => g = v6Scope1Group) v6Scope1Group := by
  intro h
  exact mldReportableGroup_neg_scope1 h.1

/-- Positive witness: leaving `ff02::1234` transitions `{ff02::1234, ff0e::1}`
to `{ff0e::1}` without disturbing `ff0e::1`. -/
theorem mld2LeaveTransition_pos :
    Mld2LeaveTransition
      (fun g => g = v6GroupA ∨ g = v6GroupB)
      (fun g => g = v6GroupB)
      v6GroupA := by
  refine ⟨mldReportableGroup_pos.1, fun a => ?_⟩
  constructor
  · intro ha
    refine ⟨Or.inr ha, ?_⟩
    rw [ha]
    decide
  · rintro ⟨ha | hb, hne⟩
    · exact absurd ha hne
    · exact hb

/-- Negative witness: `ff02::1` cannot be left (RFC 3810 §6). -/
theorem mld2LeaveTransition_neg_all_nodes :
    ¬ Mld2LeaveTransition (fun g => g = mldAllNodes) (fun _ => False) mldAllNodes := by
  intro h
  exact mldReportableGroup_neg_all_nodes h.1

/-- Negative witness: leave transition fails if the left group remains in `joined'`. -/
theorem mld2LeaveTransition_neg_not_removed :
    ¬ Mld2LeaveTransition (fun g => g = v6GroupA) (fun g => g = v6GroupA) v6GroupA := by
  intro h
  have := (h.2 v6GroupA).mp rfl
  exact this.2 rfl

/-! ### 24. `Mld2JoinReport` (RFC 3810 §§3, 5, 5.2.13, 5.2.14, 6.1) -/

/-- Positive witness: `CHANGE_TO_EXCLUDE_MODE` Report for `ff02::1234` from
`fe80::1` to `ff02::16`, Hop Limit 1, NH 58 satisfies `Mld2JoinReport`. -/
theorem mld2JoinReport_pos_link_local :
    Mld2JoinReport v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldJoinReportBytes :=
  ⟨mldReportableGroup_pos.1, mldValidReportSource_pos.1, rfl, rfl, rfl,
    mld2SingleReportEncodes_pos_join⟩

/-- Positive witness: `CHANGE_TO_EXCLUDE_MODE` Report from unspecified `::`
(before link-local acquisition, RFC 3810 §5.2.13) satisfies `Mld2JoinReport`. -/
theorem mld2JoinReport_pos_unspecified_src :
    Mld2JoinReport 0#128 mldAllMldv2Routers v6GroupA 1 58 mldJoinReportUnspecBytes := by
  refine ⟨mldReportableGroup_pos.1, mldValidReportSource_pos.2, rfl, rfl, rfl,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, ?_, ?_⟩⟩
  · unfold icmp6ChecksumVerifies
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Negative witness: wrong destination (`ff02::1` instead of `ff02::16`) fails
`Mld2JoinReport` (RFC 3810 §5.2.14). -/
theorem mld2JoinReport_neg_wrong_dst :
    ¬ Mld2JoinReport v6LinkLocalHost mldAllNodes v6GroupA 1 58 mldJoinReportBytes := by
  intro h
  exact absurd h.2.2.1 (by decide)

/-- Negative witness: Hop Limit 64 (`≠ 1`) fails `Mld2JoinReport` (RFC 3810 §5). -/
theorem mld2JoinReport_neg_bad_hop_limit :
    ¬ Mld2JoinReport v6LinkLocalHost mldAllMldv2Routers v6GroupA 64 58 mldJoinReportBytes := by
  intro h
  exact absurd h.2.2.2.1 (by decide)

/-- Negative witness: global unicast source (`2001:db8::1`) fails
`Mld2JoinReport` (RFC 3810 §5.2.13). -/
theorem mld2JoinReport_neg_global_src :
    ¬ Mld2JoinReport v6GlobalUnicast mldAllMldv2Routers v6GroupA 1 58 mldJoinReportBytes := by
  intro h
  exact mldValidReportSource_neg_global_unicast h.2.1

/-- Negative witness: reporting `ff02::1` fails `Mld2JoinReport` (RFC 3810 §6). -/
theorem mld2JoinReport_neg_all_nodes :
    ¬ Mld2JoinReport v6LinkLocalHost mldAllMldv2Routers mldAllNodes 1 58 mldJoinReportBytes := by
  intro h
  exact mldReportableGroup_neg_all_nodes h.1

/-! ### 25. `Mld2LeaveReport` (RFC 3810 §§3, 6.1) -/

/-- Positive witness: `CHANGE_TO_INCLUDE_MODE` Report for `ff02::1234` from
`fe80::1` to `ff02::16`, Hop Limit 1, NH 58 satisfies `Mld2LeaveReport`. -/
theorem mld2LeaveReport_pos :
    Mld2LeaveReport v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldLeaveReportBytes := by
  refine ⟨mldReportableGroup_pos.1, mldValidReportSource_pos.1, rfl, rfl, rfl,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, ?_, ?_⟩⟩
  · unfold icmp6ChecksumVerifies
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Negative witness: sending a `CHANGE_TO_EXCLUDE_MODE` wire report fails
`Mld2LeaveReport` (requires `CHANGE_TO_INCLUDE_MODE`, RFC 3810 §6.1). -/
theorem mld2LeaveReport_neg_wrong_record_type :
    ¬ Mld2LeaveReport v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldJoinReportBytes := by
  intro h
  exact absurd h.2.2.2.2.2.2.2.2.2.2.1 (by decide)

/-- Negative witness: leaving scope-1 group `ff01::1` fails `Mld2LeaveReport`. -/
theorem mld2LeaveReport_neg_scope1 :
    ¬ Mld2LeaveReport v6LinkLocalHost mldAllMldv2Routers v6Scope1Group 1 58 mldLeaveReportBytes := by
  intro h
  exact mldReportableGroup_neg_scope1 h.1

/-! ### 26. `Mld2QueryResponse` (RFC 3810 §§5.1.13, 5.1.14, 6.2, 6.3) -/

def mldGenQueryMsg : Mld2Query :=
  { maxRespCode := 10000#16, multicastAddress := 0#128, numSources := 0#16 }

def mldMasqMsgA : Mld2Query :=
  { maxRespCode := 1000#16, multicastAddress := v6GroupA, numSources := 0#16 }

def mldMalformedGenQueryMsg : Mld2Query :=
  { maxRespCode := 10000#16, multicastAddress := 0#128, numSources := 1#16 }

private theorem mld2SingleReportEncodes_pos_modeIsExclude :
    Mld2SingleReportEncodes v6LinkLocalHost mldAllMldv2Routers
      { recordType := .modeIsExclude, multicastAddress := v6GroupA }
      mldQueryRespBytes := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · unfold icmp6ChecksumVerifies
    rw [checksumVerifies_iff_fast]
    decide
  · rw [withChecksum_eq_fast]
    decide

/-- Positive witness: `MODE_IS_EXCLUDE` response for joined `ff02::1234` to a
valid General Query from `fe80::2` with Hop Limit 1 satisfies `Mld2QueryResponse`. -/
theorem mld2QueryResponse_pos_general :
    Mld2QueryResponse (fun g => g = v6GroupA)
      v6LinkLocalRouter 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes :=
  ⟨by unfold v6IsLinkLocal v6LinkLocalRouter; decide, rfl,
    mldReportableGroup_pos.1, rfl, Or.inl ⟨rfl, rfl⟩,
    mldValidReportSource_pos.1, rfl, rfl, rfl,
    mld2SingleReportEncodes_pos_modeIsExclude⟩

/-- Positive witness: `MODE_IS_EXCLUDE` response to a Multicast Address Specific
Query for `ff02::1234` satisfies `Mld2QueryResponse`. -/
theorem mld2QueryResponse_pos_masq :
    Mld2QueryResponse (fun g => g = v6GroupA)
      v6LinkLocalRouter 1 mldMasqMsgA
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes :=
  ⟨by unfold v6IsLinkLocal v6LinkLocalRouter; decide, rfl,
    mldReportableGroup_pos.1, rfl, Or.inr rfl,
    mldValidReportSource_pos.1, rfl, rfl, rfl,
    mld2SingleReportEncodes_pos_modeIsExclude⟩

/-- Negative witness: Query from non-link-local source `2001:db8::1` MUST be
discarded (RFC 3810 §§5.1.14, 6.2). -/
theorem mld2QueryResponse_neg_non_link_local_query_src :
    ¬ Mld2QueryResponse (fun g => g = v6GroupA)
      v6GlobalUnicast 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  exact absurd h.1 (by unfold v6IsLinkLocal v6GlobalUnicast; decide)

/-- Negative witness: Query from unspecified source `::` MUST be discarded
(RFC 3810 §5.1.14). -/
theorem mld2QueryResponse_neg_unspec_query_src :
    ¬ Mld2QueryResponse (fun g => g = v6GroupA)
      0#128 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  exact absurd h.1 (by unfold v6IsLinkLocal; decide)

/-- Negative witness: Query with Hop Limit 2 (`≠ 1`) MUST be dropped
(RFC 3810 §6.2). -/
theorem mld2QueryResponse_neg_bad_query_hop_limit :
    ¬ Mld2QueryResponse (fun g => g = v6GroupA)
      v6LinkLocalRouter 2 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  exact absurd h.2.1 (by decide)

/-- Negative witness: malformed General Query (`multicastAddress = ::` with
`numSources = 1`) fails `Mld2QueryResponse` (RFC 3810 §5.1.13). -/
theorem mld2QueryResponse_neg_malformed_general_query :
    ¬ Mld2QueryResponse (fun g => g = v6GroupA)
      v6LinkLocalRouter 1 mldMalformedGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  rcases h.2.2.2.2.1 with ⟨_, hns⟩ | haddr
  · exact absurd hns (by decide)
  · exact absurd haddr (by decide)

/-- Negative witness: unjoined group does not respond to a Query. -/
theorem mld2QueryResponse_neg_not_joined :
    ¬ Mld2QueryResponse (fun _ => False)
      v6LinkLocalRouter 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers v6GroupA 1 58 mldQueryRespBytes := by
  intro h
  exact h.2.2.2.1

/-- Negative witness: never send a Query response for `ff02::1` (RFC 3810 §6). -/
theorem mld2QueryResponse_neg_all_nodes :
    ¬ Mld2QueryResponse (fun _ => True)
      v6LinkLocalRouter 1 mldGenQueryMsg
      v6LinkLocalHost mldAllMldv2Routers mldAllNodes 1 58 mldQueryRespBytes := by
  intro h
  exact mldReportableGroup_neg_all_nodes h.2.2.1

end MulticastWitnesses

end FictionetSpec.Ip
