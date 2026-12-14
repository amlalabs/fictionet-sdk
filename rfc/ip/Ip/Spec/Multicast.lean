module

public import Ip.Spec.Multicast.Part1

section

@[expose] public section

set_option autoImplicit false

namespace FictionetSpec.Ip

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

/-! ### 11. `Igmp2QueryResponse` (RFC 2236 §§3, 6) -/

def igmpGenQueryMsg : Igmp2Message :=
  { kind := .query, maxRespTime := 100#8, group := 0#32 }

def igmpGroupQueryMsgA : Igmp2Message :=
  { kind := .query, maxRespTime := 10#8, group := v4GroupA }

def igmpGroupQueryMsgB : Igmp2Message :=
  { kind := .query, maxRespTime := 10#8, group := v4GroupB }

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

/-! ### 26. `Mld2QueryResponse` (RFC 3810 §§5.1.13, 5.1.14, 6.2, 6.3) -/

def mldGenQueryMsg : Mld2Query :=
  { maxRespCode := 10000#16, multicastAddress := 0#128, numSources := 0#16 }

def mldMasqMsgA : Mld2Query :=
  { maxRespCode := 1000#16, multicastAddress := v6GroupA, numSources := 0#16 }

def mldMalformedGenQueryMsg : Mld2Query :=
  { maxRespCode := 10000#16, multicastAddress := 0#128, numSources := 1#16 }

end MulticastWitnesses

end FictionetSpec.Ip

end
