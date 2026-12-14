import WirePrelude

section

/-!
# MPTCP wire specification

RFC 8684 option codecs, wire values, authentication and checksums.
Connection state, negotiation histories and their MUST table are in
MptcpProtocolRules, beside this file.

## MUST table

| RFC section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| 8684 3.1 | Send the extensibility bit B as zero | `decodeCapable`, `Encodes` |
| 8684 3.1 | SHA256-only senders set H and clear D through G | `capableSenderOk` |
| 8684 3.1 | Token is the leading 32 digest bits | `token` |
| 8684 3.1 | IDSN is the trailing 64 digest bits | `idsn` |
| 8684 3.1 | Hash keys in network order; trailing bits mean rightmost digest bits | `be64`, `token`, `idsn` |
| 8684 3.2 | Send JOIN SYN reserved bits as zero | `senderReservedZero` |
| 8684 3.2 | Send JOIN ACK reserved bits as zero | `senderReservedZero` |
| 8684 3.3 | Send DSS reserved bits as zero | `senderReservedZero` |
| 8684 3.4.1 | Clear ADD_ADDR reserved bits when sending and ignore them when receiving | `senderReservedZero`, `decodeAddAddr` |
| 8684 3.6 | Clear MP_TCPRST reserved flags when sending and ignore them when receiving | `senderReservedZero`, `decode` |
| 6824 3.1 | SHA1-only v0 wire senders set H and clear C through G | `capableSenderOk` |
-/

namespace MptcpSpec

/-! ## Bytes and integers -/

abbrev Bytes := List UInt8

/-- Big-endian (network byte order) value of a byte string. -/
def beNat (bs : Bytes) : Nat := Wire.beNat (bs.map (fun b => ⟨b.toBitVec⟩))

def u16 (bs : Bytes) : UInt16 := UInt16.ofNat (beNat bs)
def u32 (bs : Bytes) : UInt32 := UInt32.ofNat (beNat bs)
def u64 (bs : Bytes) : UInt64 := UInt64.ofNat (beNat bs)

/-- Bit `i` of an octet, bit 0 being the least significant (rightmost in the
RFC figures). -/
def bit (b : UInt8) (i : Nat) : Bool := b.toNat / 2 ^ i % 2 == 1

/- RFC 8684 §7.1, verbatim:

   IANA has updated the "TCP Option Kind Numbers" registry to point to
   this document for Multipath TCP, as shown in Table 1:
-/
/-- §7.1: the TCP option kind assigned to MPTCP. -/
def mptcpKind : Nat := 30

/- RFC 8684 §7.2, verbatim:

   The 4-bit MPTCP subtype in the "MPTCP Option Subtypes" subregistry
   under the "Transmission Control Protocol (TCP) Parameters" registry
   was defined in [RFC6824].  Since [RFC6824] is an Experimental RFC and
   not a Standards Track RFC, and since no further entries have occurred
   beyond those pointing to [RFC6824], IANA has replaced the existing
   registry with the contents of Table 2 and with the following
   explanatory note.

                      Table 2: MPTCP Option Subtypes
-/
/-- §7.2 subtype values. 0x9 through 0xe are unassigned; 0xf is
MP_EXPERIMENTAL, reserved for private use. -/
def stCapable : Nat := 0x0
def stJoin : Nat := 0x1
def stDss : Nat := 0x2
def stAddAddr : Nat := 0x3
def stRemoveAddr : Nat := 0x4
def stPrio : Nat := 0x5
def stFail : Nat := 0x6
def stFastClose : Nat := 0x7
def stTcpRst : Nat := 0x8
def stExperimental : Nat := 0xf

/- RFC 8684 §3.1, verbatim:

   The contents of the option are determined by the SYN and ACK flags of
   the packet, along with the option's Length field.  In Figure 4,
   "Sender" and "Receiver" refer to the sender or receiver of the TCP
   packet (which can be either host).
-/
/-- The TCP header flags of the segment that carries the option. MP_CAPABLE
(§3.1) and MP_JOIN (§3.2) have different forms on SYN, SYN/ACK and ACK. -/
structure SegFlags where
  syn : Bool
  ack : Bool
  rst : Bool
  deriving DecidableEq, Repr

/-! ## Decoded option values -/

/- RFC 8684 §3.1, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-------+---------------+
     |     Kind      |    Length     |Subtype|Version|A|B|C|D|E|F|G|H|
     +---------------+---------------+-------+-------+---------------+
     |                   Option Sender's Key (64 bits)               |
     |                      (if option Length > 4)                   |
     |                                                               |
     +---------------------------------------------------------------+
     |                  Option Receiver's Key (64 bits)              |
     |                      (if option Length > 12)                  |
     |                                                               |
     +-------------------------------+-------------------------------+
     |  Data-Level Length (16 bits)  |  Checksum (16 bits, optional) |
     +-------------------------------+-------------------------------+

   A:            The leftmost bit, labeled "A", SHOULD be set to 1 to
                 indicate "Checksum required", unless the system
                 administrator has decided that checksums are not
                 required (for example, if the environment is controlled
                 and no middleboxes exist that might adjust the
                 payload).

   C:            The third bit, labeled "C", is set to 1 to indicate
                 that the sender of this option will not accept
                 additional MPTCP subflows to the source address and
                 port, and therefore the receiver MUST NOT try to open
                 any additional subflows toward this address and port.
                 This improves efficiency in situations where the sender
                 knows a restriction is in place -- for example, if the
                 sender is behind a strict NAT or operating behind a
                 legacy Layer 4 load balancer.
-/
/-- MP_CAPABLE v1 flags (RFC 8684 §3.1, Table 3). Bit "B" is not a field: a
decoded option always has B = 0 (B = 1 is `capableExtensibility`). -/
structure FlagsV1 where
  /-- "A": checksum required. -/
  checksumRequired : Bool := true
  /-- "C": the sender will not accept additional subflows to the source
  address and port; the receiver MUST NOT try to open any toward them. -/
  noNewSubflowsToSource : Bool := false
  /-- Bits "D" through "H" as a 5-bit number, "H" (HMAC-SHA256) being bit 0. -/
  crypto : Nat := 1
  deriving DecidableEq, Repr

/- RFC 6824 §3.1, verbatim:

                           1                   2                   3
       0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
      +---------------+---------------+-------+-------+---------------+
      |     Kind      |    Length     |Subtype|Version|A|B|C|D|E|F|G|H|
      +---------------+---------------+-------+-------+---------------+
      |                   Option Sender's Key (64 bits)               |
      |                                                               |
      |                                                               |
      +---------------------------------------------------------------+
      |                  Option Receiver's Key (64 bits)              |
      |                     (if option Length == 20)                  |
      |                                                               |
      +---------------------------------------------------------------+
-/
/-- MP_CAPABLE v0 flags (RFC 6824 §3.1). Bits "C" through "H" are the crypto
bits in v0, "H" (HMAC-SHA1) being bit 0. -/
structure FlagsV0 where
  checksumRequired : Bool
  crypto : Nat
  deriving DecidableEq, Repr

/- RFC 8684 §3.1, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-------+---------------+
     |     Kind      |    Length     |Subtype|Version|A|B|C|D|E|F|G|H|
     +---------------+---------------+-------+-------+---------------+
     |                   Option Sender's Key (64 bits)               |
     |                      (if option Length > 4)                   |
     |                                                               |
     +---------------------------------------------------------------+
     |                  Option Receiver's Key (64 bits)              |
     |                      (if option Length > 12)                  |
     |                                                               |
     +-------------------------------+-------------------------------+
     |  Data-Level Length (16 bits)  |  Checksum (16 bits, optional) |
     +-------------------------------+-------------------------------+

              Figure 4: Multipath Capable (MP_CAPABLE) Option

   *  SYN (A->B): only the first 4 octets (Length = 4).

   *  SYN/ACK (B->A): B's key for this connection (Length = 12).

   *  ACK (no data) (A->B): A's key followed by B's key (Length = 20).

   *  ACK (with first data) (A->B): A's key followed by B's key followed
      by Data-Level Length, and optional Checksum (Length = 22 or 24).
-/
/-- The forms of MP_CAPABLE. "Sender" and "receiver" are the sender and
receiver of the segment (§3.1). -/
inductive Capable where
  /-- RFC 8684 §3.1, SYN (A->B), Length = 4. `version` is the requested
  version (≥ 1; a v1 responder answers with a version ≤ it). -/
  | synV1 (version : Nat) (flags : FlagsV1)
  /-- RFC 8684 §3.1, SYN/ACK (B->A), Length = 12: B's key. -/
  | synAckV1 (flags : FlagsV1) (senderKey : UInt64)
  /-- RFC 8684 §3.1, ACK without data (A->B), Length = 20: A's key, B's key. -/
  | ackV1 (flags : FlagsV1) (senderKey receiverKey : UInt64)
  /-- RFC 8684 §3.1, ACK with first data (A->B), Length = 22 (no checksum) or
  24 (checksum). -/
  | ackDataV1 (flags : FlagsV1) (senderKey receiverKey : UInt64)
      (dataLevelLength : UInt16) (checksum : Option UInt16)
  /-- RFC 6824 §3.1, SYN (A->B), Length = 12: A's key. -/
  | synV0 (flags : FlagsV0) (senderKey : UInt64)
  /-- RFC 6824 §3.1, SYN/ACK (B->A), Length = 12: B's key. -/
  | synAckV0 (flags : FlagsV0) (senderKey : UInt64)
  /-- RFC 6824 §3.1, ACK (A->B), Length = 20: A's key, B's key. -/
  | ackV0 (flags : FlagsV0) (senderKey receiverKey : UInt64)
  deriving DecidableEq, Repr

/- RFC 8684 §3.3, verbatim:

   *  a = Data ACK is 8 octets (if not set, Data ACK is 4 octets)

   *  m = Data Sequence Number is 8 octets (if not set, DSN is 4 octets)
-/
/-- A sequence number field that is either 4 or 8 octets on the wire
(§3.3: flags "a" and "m"). -/
inductive SeqField where
  | short (v : UInt32)
  | long (v : UInt64)
  deriving DecidableEq, Repr

/- RFC 8684 §3.3, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+----------------------+
     |     Kind      |    Length     |Subtype| (reserved) |F|m|M|a|A|
     +---------------+---------------+-------+----------------------+
     |           Data ACK (4 or 8 octets, depending on flags)       |
     +--------------------------------------------------------------+
     |   Data Sequence Number (4 or 8 octets, depending on flags)   |
     +--------------------------------------------------------------+
     |              Subflow Sequence Number (4 octets)              |
     +-------------------------------+------------------------------+
     |  Data-Level Length (2 octets) |      Checksum (2 octets)     |
     +-------------------------------+------------------------------+

   *  M = Data Sequence Number (DSN), Subflow Sequence Number (SSN),
      Data-Level Length, and Checksum (if negotiated) present
-/
/-- §3.3.1: the Data Sequence Mapping part of DSS. -/
structure Mapping where
  dsn : SeqField
  /-- Relative subflow sequence number (the SYN is 0). -/
  ssn : UInt32
  /-- 0 is the reserved value meaning an infinite mapping. -/
  dataLevelLength : UInt16
  /-- Present iff the option length says so (§3.3). -/
  checksum : Option UInt16
  deriving DecidableEq, Repr

/- RFC 8684 §3.3, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+----------------------+
     |     Kind      |    Length     |Subtype| (reserved) |F|m|M|a|A|
     +---------------+---------------+-------+----------------------+
     |           Data ACK (4 or 8 octets, depending on flags)       |
     +--------------------------------------------------------------+
     |   Data Sequence Number (4 or 8 octets, depending on flags)   |
     +--------------------------------------------------------------+
     |              Subflow Sequence Number (4 octets)              |
     +-------------------------------+------------------------------+
     |  Data-Level Length (2 octets) |      Checksum (2 octets)     |
     +-------------------------------+------------------------------+

                Figure 9: Data Sequence Signal (DSS) Option

   *  A = Data ACK present

   The "F" flag indicates "Data FIN".  If present, this means that this
   mapping covers the final data from the sender.  This is the
   connection-level equivalent of the FIN flag in single-path TCP.  A
   connection is not closed unless there has been a Data FIN exchange,
   an MP_FASTCLOSE (Section 3.5) message, or an implementation-specific
   connection-level send timeout.  The purpose of the Data FIN and the
   interactions between this flag, the subflow-level FIN flag, and the
   Data Sequence Mapping are described in Section 3.3.3.  The remaining
   reserved bits MUST be set to 0 by an implementation of this
   specification.
-/
/-- §3.3, Figure 9. -/
structure Dss where
  dataAck : Option SeqField := none
  mapping : Option Mapping := none
  /-- Flag "F": DATA_FIN. -/
  dataFin : Bool := false
  deriving DecidableEq, Repr

/- RFC 8684 §3.4.1, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-------+---------------+
     |     Kind      |     Length    |Subtype|(rsv)|E|  Address ID   |
     +---------------+---------------+-------+-------+---------------+
     |           Address (IPv4: 4 octets / IPv6: 16 octets)          |
     +-------------------------------+-------------------------------+
     |   Port (2 octets, optional)   |                               |
     +-------------------------------+                               |
     |                Truncated HMAC (8 octets, if E=0)              |
     |                               +-------------------------------+
     |                               |
     +-------------------------------+
-/
/-- §3.4.1: IPv4 (4 octets) or IPv6 (16 octets), told apart by the length. -/
inductive IpAddr where
  | v4 (octets : Bytes)
  | v6 (octets : Bytes)
  deriving DecidableEq, Repr

/- RFC 8684 §3.4.1, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-------+---------------+
     |     Kind      |     Length    |Subtype|(rsv)|E|  Address ID   |
     +---------------+---------------+-------+-------+---------------+
     |           Address (IPv4: 4 octets / IPv6: 16 octets)          |
     +-------------------------------+-------------------------------+
     |   Port (2 octets, optional)   |                               |
     +-------------------------------+                               |
     |                Truncated HMAC (8 octets, if E=0)              |
     |                               +-------------------------------+
     |                               |
     +-------------------------------+
-/
/-- RFC 8684 section 3.4.1: the address family determines its wire length. -/
def IpAddr.Valid : IpAddr → Prop
  | .v4 o => o.length = 4
  | .v6 o => o.length = 16

/- RFC 8684 §3.4.1, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-------+---------------+
     |     Kind      |     Length    |Subtype|(rsv)|E|  Address ID   |
     +---------------+---------------+-------+-------+---------------+
     |           Address (IPv4: 4 octets / IPv6: 16 octets)          |
     +-------------------------------+-------------------------------+
     |   Port (2 octets, optional)   |                               |
     +-------------------------------+                               |
     |                Truncated HMAC (8 octets, if E=0)              |
     |                               +-------------------------------+
     |                               |
     +-------------------------------+

                  Figure 12: Add Address (ADD_ADDR) Option
-/
/-- §3.4.1, Figure 12. -/
structure AddAddr where
  /-- Flag "E": this is the echo of a received ADD_ADDR. -/
  echo : Bool := false
  addrId : UInt8
  addr : IpAddr
  port : Option UInt16
  /-- Present iff E = 0. -/
  truncHmac : Option UInt64 := none
  deriving DecidableEq, Repr

/- RFC 8684 §3.6, verbatim:

   "Reason" is an 8-bit field that indicates the reason code for the
   termination of the subflow.  The following codes are defined in this
   document:

   *  Unspecified error (code 0x00).  This is the default error; it
      implies that the subflow is no longer available.  The presence of
      this option shows that the RST was generated by an MPTCP-aware
      device.

   *  MPTCP-specific error (code 0x01).  An error has been detected in
      the processing of MPTCP options.  This is the usual reason code to
      return in the cases where a RST is being sent to close a subflow
      because of an invalid response.

   *  Lack of resources (code 0x02).  This code indicates that the
      sending host does not have enough resources to support the
      terminated subflow.

   *  Administratively prohibited (code 0x03).  This code indicates that
      the requested subflow is prohibited by the policies of the sending
      host.

   *  Too much outstanding data (code 0x04).  This code indicates that
      there is an excessive amount of data that needs to be transmitted
      over the terminated subflow while having already been acknowledged
      over one or more other subflows.  This may occur if a path has
      been unavailable for a short period and it is more efficient to
      reset and start again than it is to retransmit the queued data.

   *  Unacceptable performance (code 0x05).  This code indicates that
      the performance of this subflow was too low compared to the other
      subflows of this Multipath TCP connection.

   *  Middlebox interference (code 0x06).  Middlebox interference has
      been detected over this subflow, making MPTCP signaling invalid.
      For example, this may be sent if the checksum does not validate.
-/
/- RFC 8684 §7.4, verbatim:

   IANA has created a further subregistry, "MPTCP MP_TCPRST Reason
   Codes" under the "Transmission Control Protocol (TCP) Parameters"
   registry, based on the reason code in the MP_TCPRST (Section 3.6)
   message.  Initial values for this registry are given in Table 4;
   future assignments are to be defined by Specification Required as
   defined by [RFC8126].  Assignments consist of the value of the code,
   a short description of its meaning, and a reference to its
   specification.  The maximum value is 0xff.
-/
/-- §3.6 and §7.4 (Table 4). The registry runs to 0xff; codes this RFC does
not define are carried as `other`. -/
inductive TcpRstReason where
  | unspecified
  | mptcpSpecific
  | lackOfResources
  | adminProhibited
  | tooMuchOutstandingData
  | unacceptablePerformance
  | middleboxInterference
  | other (code : UInt8)
  deriving DecidableEq, Repr

def TcpRstReason.ofCode (c : UInt8) : TcpRstReason :=
  match c.toNat with
  | 0 => .unspecified
  | 1 => .mptcpSpecific
  | 2 => .lackOfResources
  | 3 => .adminProhibited
  | 4 => .tooMuchOutstandingData
  | 5 => .unacceptablePerformance
  | 6 => .middleboxInterference
  | _ => .other c

/- RFC 8684 §3, verbatim:

   Throughout this document, when reference is made to an MPTCP option
   by symbolic name, such as "MP_CAPABLE", this refers to a TCP option
   with the single MPTCP option type, and with the subtype value of the
   symbolic name as defined in Section 7.  This subtype is a 4-bit field
   -- the first 4 bits of the option payload, as shown in Figure 3.  The
   MPTCP messages are defined in the following sections.
-/
/-- Every MPTCP option this spec decodes. -/
inductive MptcpOption where
  | capable (c : Capable)
  /-- §3.2 Figure 5 (SYN, Length = 12). -/
  | joinSyn (backup : Bool) (addrId : UInt8) (receiverToken : UInt32) (senderNonce : UInt32)
  /-- §3.2 Figure 6 (SYN/ACK, Length = 16): leftmost 64 bits of the HMAC. -/
  | joinSynAck (backup : Bool) (addrId : UInt8) (truncHmac : UInt64) (senderNonce : UInt32)
  /-- §3.2 Figure 7 (ACK, Length = 24): leftmost 160 bits (20 octets) of the
  HMAC. -/
  | joinAck (hmac : Bytes)
  | dss (d : Dss)
  | addAddr (a : AddAddr)
  /-- §3.4.2 Figure 13 (Length = 3 + n, n ≥ 1). -/
  | removeAddr (addrIds : Bytes)
  /-- §3.3.8 Figure 11 (Length = 3). -/
  | prio (backup : Bool)
  /-- §3.7 Figure 16 (Length = 12): always the 64-bit DSN. -/
  | fail (dsn : UInt64)
  /-- §3.5 Figure 14 (Length = 12). -/
  | fastClose (receiverKey : UInt64)
  /-- §3.6 Figure 15 (Length = 4). -/
  | tcpRst (transient : Bool) (reason : TcpRstReason)
  /-- §7.2 subtype 0xf: low nibble of the subtype octet and the octets after
  it; no layout is defined. -/
  | experimental (lowNibble : Nat) (payload : Bytes)
  deriving DecidableEq, Repr

/-! ## Rejections -/

inductive DecodeError where
  /-- Fewer than 3 octets: no Kind, Length and Subtype. -/
  | tooShort
  /-- Kind is not 30 (§7.1). -/
  | notMptcpKind
  /-- The Length octet does not equal the number of octets of the option
  (§3: Length counts Kind and Length). -/
  | lengthFieldMismatch
  /-- RFC 8684 §3 uses TCP options: at most 40 octets fit in the TCP header
  (RFC 9293 §3.1, four-bit Data Offset and 20-octet fixed header). -/
  | optionTooLong
  /-- Subtype 0x9 to 0xe: unassigned (§7.2). -/
  | unassignedSubtype (subtype : Nat)
  /-- MP_CAPABLE on a segment that is none of SYN, SYN/ACK, ACK (§3.1). -/
  | capableBadSegment
  /-- MP_CAPABLE with a version this spec defines no layout for on this
  segment (§3.1: only v1 and the v0 forms of RFC 6824). -/
  | capableUnsupportedVersion (version : Nat)
  /-- MP_CAPABLE with B = 1 (RFC 8684 §3.1, RFC 6824 §3.1): no layout is
  defined. `version` decides the reaction (`CapableErrorReaction`). -/
  | capableExtensibility (version : Nat)
  /-- MP_CAPABLE with all crypto bits 0 (§3.1: D..H in v1; RFC 6824: C..H in
  v0): MUST be treated as invalid and ignored. -/
  | capableNoCrypto
  /-- MP_CAPABLE whose length is not the one for its version and segment. -/
  | capableBadLength
  /-- MP_JOIN on a segment that is none of SYN, SYN/ACK, ACK (§3.2). -/
  | joinBadSegment
  | joinBadLength
  /-- DSS whose length does not match its flags (§3.3). -/
  | dssBadLength
  /-- ADD_ADDR whose length matches no address family and port choice for its
  E flag (§3.4.1). -/
  | addAddrBadLength
  /-- REMOVE_ADDR with no Address ID (§3.4.2: Length = 3 + n, n ≥ 1). -/
  | removeAddrBadLength
  | prioBadLength
  | failBadLength
  | fastCloseBadLength
  | tcpRstBadLength
  deriving DecidableEq, Repr

/-! ## Decoding -/

def flagsV1 (fl : UInt8) : FlagsV1 :=
  { checksumRequired := bit fl 7, noNewSubflowsToSource := bit fl 5, crypto := fl.toNat % 32 }

def flagsV0 (fl : UInt8) : FlagsV0 :=
  { checksumRequired := bit fl 7, crypto := fl.toNat % 64 }

/- RFC 8684 §3.1, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-------+---------------+
     |     Kind      |    Length     |Subtype|Version|A|B|C|D|E|F|G|H|
     +---------------+---------------+-------+-------+---------------+
     |                   Option Sender's Key (64 bits)               |
     |                      (if option Length > 4)                   |
     |                                                               |
     +---------------------------------------------------------------+
     |                  Option Receiver's Key (64 bits)              |
     |                      (if option Length > 12)                  |
     |                                                               |
     +-------------------------------+-------------------------------+
     |  Data-Level Length (16 bits)  |  Checksum (16 bits, optional) |
     +-------------------------------+-------------------------------+

   *  SYN (A->B): only the first 4 octets (Length = 4).

   *  ACK (with first data) (A->B): A's key followed by B's key followed
      by Data-Level Length, and optional Checksum (Length = 22 or 24).

   A crypto algorithm MUST be specified.  If flag bits "D" through "H"
   are all 0, the MP_CAPABLE option MUST be treated as invalid and
   ignored (that is, it must be treated as a regular TCP handshake).
-/
/-- MP_CAPABLE (subtype 0x0). `version` is the low nibble of the subtype octet,
`rest` the octets after it (the flags octet first). Lengths: RFC 8684 §3.1
(v1: SYN 4, SYN/ACK 12, ACK 20, ACK with data 22 or 24) and RFC 6824 §3.1
(v0: SYN 12, SYN/ACK 12, ACK 20). -/
def decodeCapable (ctx : SegFlags) (version : Nat) (rest : Bytes) :
    Except DecodeError MptcpOption :=
  match rest with
  | [] => .error .capableBadLength
  | fl :: body =>
    if ¬(ctx.syn = true ∨ ctx.ack = true) then .error .capableBadSegment
    -- A version above 1 can only be a proposal in a SYN (the responder answers
    -- with a version ≤ the SYN's, §3.1); this host speaks v1 there.
    else if 2 ≤ version ∧ ¬(ctx.syn = true ∧ ctx.ack = false) then
      .error (.capableUnsupportedVersion version)
    else if bit fl 6 then .error (.capableExtensibility version)
    else if version = 0 then
      let f := flagsV0 fl
      if f.crypto = 0 then .error .capableNoCrypto
      else if body.length = 8 ∧ ctx.syn = true ∧ ctx.ack = false then
        .ok (.capable (.synV0 f (u64 body)))
      else if body.length = 8 ∧ ctx.syn = true ∧ ctx.ack = true then
        .ok (.capable (.synAckV0 f (u64 body)))
      else if body.length = 16 ∧ ctx.syn = false ∧ ctx.ack = true then
        .ok (.capable (.ackV0 f (u64 (body.take 8)) (u64 (body.drop 8))))
      else .error .capableBadLength
    else
      let f := flagsV1 fl
      if f.crypto = 0 then .error .capableNoCrypto
      else if body.length = 0 ∧ ctx.syn = true ∧ ctx.ack = false then
        .ok (.capable (.synV1 version f))
      else if body.length = 8 ∧ ctx.syn = true ∧ ctx.ack = true then
        .ok (.capable (.synAckV1 f (u64 body)))
      else if body.length = 16 ∧ ctx.syn = false ∧ ctx.ack = true then
        .ok (.capable (.ackV1 f (u64 (body.take 8)) (u64 ((body.drop 8).take 8))))
      else if body.length = 18 ∧ ctx.syn = false ∧ ctx.ack = true then
        .ok (.capable (.ackDataV1 f (u64 (body.take 8)) (u64 ((body.drop 8).take 8))
          (u16 ((body.drop 16).take 2)) none))
      else if body.length = 20 ∧ ctx.syn = false ∧ ctx.ack = true then
        .ok (.capable (.ackDataV1 f (u64 (body.take 8)) (u64 ((body.drop 8).take 8))
          (u16 ((body.drop 16).take 2)) (some (u16 ((body.drop 18).take 2)))))
      else .error .capableBadLength

/- RFC 8684 §3.2, verbatim:

        Figure 5: Join Connection (MP_JOIN) Option (for Initial SYN)

   The MP_JOIN option on packets with the SYN flag set also includes
   4 bits of flags, 3 of which are currently reserved and MUST be set to
   0 by the sender.  The final bit, labeled "B", indicates whether the
   sender of this option (1) wishes this subflow to be used as a backup
   path (B=1) in the event of failure of other paths or (2) wants the
   subflow to be used as part of the connection immediately.  By setting
   B=1, the sender of the option is requesting that the other host only
   send data on this subflow if there are no available subflows where
   B=0.  Subflow policy is discussed in more detail in Section 3.3.8.

    Figure 6: Join Connection (MP_JOIN) Option (for Responding SYN/ACK)

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-----------------------+
     |     Kind      |  Length = 24  |Subtype|      (reserved)       |
     +---------------+---------------+-------+-----------------------+
     |                                                               |
     |                                                               |
     |              Sender's Truncated HMAC (160 bits)               |
     |                                                               |
     |                                                               |
     +---------------------------------------------------------------+
-/
/-- MP_JOIN (subtype 0x1), §3.2. `lo` is the low nibble of the subtype octet:
on SYN and SYN/ACK it is (rsv,rsv,rsv,B); on the ACK it starts the 12
reserved bits. -/
def decodeJoin (ctx : SegFlags) (lo : Nat) (rest : Bytes) : Except DecodeError MptcpOption :=
  if ctx.syn = true ∧ ctx.ack = false then
    match rest with
    | aid :: body =>
      if body.length = 8 then
        .ok (.joinSyn (lo % 2 == 1) aid (u32 (body.take 4)) (u32 (body.drop 4)))
      else .error .joinBadLength
    | [] => .error .joinBadLength
  else if ctx.syn = true ∧ ctx.ack = true then
    match rest with
    | aid :: body =>
      if body.length = 12 then
        .ok (.joinSynAck (lo % 2 == 1) aid (u64 (body.take 8)) (u32 (body.drop 8)))
      else .error .joinBadLength
    | [] => .error .joinBadLength
  else if ctx.syn = false ∧ ctx.ack = true then
    match rest with
    | _ :: body => if body.length = 20 then .ok (.joinAck body) else .error .joinBadLength
    | [] => .error .joinBadLength
  else .error .joinBadSegment

def seqField (wide : Bool) (bs : Bytes) : SeqField :=
  if wide then .long (u64 bs) else .short (u32 bs)

/- RFC 8684 §3.3, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+----------------------+
     |     Kind      |    Length     |Subtype| (reserved) |F|m|M|a|A|
     +---------------+---------------+-------+----------------------+
     |           Data ACK (4 or 8 octets, depending on flags)       |
     +--------------------------------------------------------------+
     |   Data Sequence Number (4 or 8 octets, depending on flags)   |
     +--------------------------------------------------------------+
     |              Subflow Sequence Number (4 octets)              |
     +-------------------------------+------------------------------+
     |  Data-Level Length (2 octets) |      Checksum (2 octets)     |
     +-------------------------------+------------------------------+

   The flags "a" and "m" only have meaning if the corresponding "A" or
   "M" flags are set; otherwise, they will be ignored.  The maximum
   length of this option, with all flags set, is 28 octets.

   Note that the checksum is only present in this option if the use of
   MPTCP checksumming has been negotiated at the MP_CAPABLE handshake
   (see Section 3.1).  The presence of the checksum can be inferred from
   the length of the option.  If a checksum is present but its use had
   not been negotiated in the MP_CAPABLE handshake, the receiver MUST
   close the subflow with a RST, as it is not behaving as negotiated.
   If a checksum is not present when its use has been negotiated, the
   receiver MUST close the subflow with a RST, as it is considered
   broken.  In both cases, this RST SHOULD be accompanied by an
   MP_TCPRST option (Section 3.6) with the reason code for an "MPTCP-
   specific error".
-/
/-- DSS (subtype 0x2), §3.3 Figure 9. The flag octet is (rsv,rsv,rsv,F,m,M,a,A).
"a" and "m" only have meaning when "A" or "M" is set; otherwise they are
ignored. The checksum's presence is inferred from the length. Maximum length
is 28. -/
def decodeDss (rest : Bytes) : Except DecodeError MptcpOption :=
  match rest with
  | [] => .error .dssBadLength
  | fl :: body =>
    let fA := bit fl 0
    let fa := bit fl 1
    let fM := bit fl 2
    let fm := bit fl 3
    let fF := bit fl 4
    let ackLen := if fA then (if fa then 8 else 4) else 0
    let dsnLen := if fm then 8 else 4
    let ack := if fA then some (seqField fa (body.take ackLen)) else none
    let mb := body.drop ackLen
    if fM then
      let mapLen := dsnLen + 4 + 2
      let mk (cs : Option UInt16) : Mapping :=
        { dsn := seqField fm (mb.take dsnLen),
          ssn := u32 ((mb.drop dsnLen).take 4),
          dataLevelLength := u16 ((mb.drop (dsnLen + 4)).take 2),
          checksum := cs }
      if body.length = ackLen + mapLen then
        .ok (.dss { dataAck := ack, mapping := some (mk none), dataFin := fF })
      else if body.length = ackLen + mapLen + 2 then
        .ok (.dss { dataAck := ack, mapping := some (mk (some (u16 (mb.drop mapLen)))),
                    dataFin := fF })
      else .error .dssBadLength
    else if body.length = ackLen then
      .ok (.dss { dataAck := ack, mapping := none, dataFin := fF })
    else .error .dssBadLength

/- RFC 8684 §3.4.1, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-------+---------------+
     |     Kind      |     Length    |Subtype|(rsv)|E|  Address ID   |
     +---------------+---------------+-------+-------+---------------+
     |           Address (IPv4: 4 octets / IPv6: 16 octets)          |
     +-------------------------------+-------------------------------+
     |   Port (2 octets, optional)   |                               |
     +-------------------------------+                               |
     |                Truncated HMAC (8 octets, if E=0)              |
     |                               +-------------------------------+
     |                               |
     +-------------------------------+

   A set of four flags is present after the subtype and before the
   Address ID.  Only the rightmost bit -- labeled "E" -- is assigned in
   this specification.  The other bits are currently unassigned; they
   MUST be set to 0 by a sender and MUST be ignored by the receiver.
-/
/-- ADD_ADDR (subtype 0x3), §3.4.1 Figure 12. `lo` = (rsv,rsv,rsv,E). The
unassigned bits MUST be ignored by the receiver. Address (4 or 16), optional
port (2), and the truncated HMAC (8) iff E = 0. -/
def decodeAddAddr (lo : Nat) (rest : Bytes) : Except DecodeError MptcpOption :=
  match rest with
  | [] => .error .addAddrBadLength
  | aid :: body =>
    let echo := lo % 2 == 1
    let hmacLen := if echo then 0 else 8
    if body.length < hmacLen then .error .addAddrBadLength
    else
      let ap := body.take (body.length - hmacLen)
      let hm := if echo then none else some (u64 (body.drop (body.length - hmacLen)))
      let mk (a : IpAddr) (p : Option UInt16) : MptcpOption :=
        .addAddr { echo := echo, addrId := aid, addr := a, port := p, truncHmac := hm }
      if ap.length = 4 then .ok (mk (.v4 ap) none)
      else if ap.length = 6 then .ok (mk (.v4 (ap.take 4)) (some (u16 (ap.drop 4))))
      else if ap.length = 16 then .ok (mk (.v6 ap) none)
      else if ap.length = 18 then .ok (mk (.v6 (ap.take 16)) (some (u16 (ap.drop 16))))
      else .error .addAddrBadLength

/- RFC 8684 §3, verbatim:

   All MPTCP operations are signaled using optional TCP header fields.
   A single TCP option number ("Kind") has been assigned by IANA for
   MPTCP (see Section 7), and then individual messages will be
   determined by a "subtype", the values of which are also stored in an
   IANA registry (and are also listed in Section 7).  As with all TCP
   options, the Length field is specified in bytes and includes the
   2 bytes of Kind and Length.

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +---------------+---------------+-------+-----------------------+
     |     Kind      |    Length     |Subtype|                       |
     +---------------+---------------+-------+                       |
     |                     Subtype-specific data                     |
     |                       (variable length)                       |
     +---------------------------------------------------------------+
-/
/-- Decode one MPTCP option: `opt` is the whole TCP option, Kind and Length
included (§3, Figure 3). -/
def decode (ctx : SegFlags) (opt : Bytes) : Except DecodeError MptcpOption :=
  match opt with
  | k :: len :: b2 :: rest =>
    if k.toNat ≠ mptcpKind then .error .notMptcpKind
    else if len.toNat ≠ opt.length then .error .lengthFieldMismatch
    else if opt.length > 40 then .error .optionTooLong
    else
      let st := b2.toNat / 16
      let lo := b2.toNat % 16
      if st = stCapable then decodeCapable ctx lo rest
      else if st = stJoin then decodeJoin ctx lo rest
      else if st = stDss then decodeDss rest
      else if st = stAddAddr then decodeAddAddr lo rest
      else if st = stRemoveAddr then
        -- (resvd) nibble: no rule is given; it carries no meaning.
        if rest.length ≥ 1 then .ok (.removeAddr rest) else .error .removeAddrBadLength
      else if st = stPrio then
        if rest.length = 0 then .ok (.prio (lo % 2 == 1)) else .error .prioBadLength
      else if st = stFail then
        match rest with
        | _ :: dsn => if dsn.length = 8 then .ok (.fail (u64 dsn)) else .error .failBadLength
        | [] => .error .failBadLength
      else if st = stFastClose then
        match rest with
        | _ :: key =>
          if key.length = 8 then .ok (.fastClose (u64 key)) else .error .fastCloseBadLength
        | [] => .error .fastCloseBadLength
      else if st = stTcpRst then
        match rest with
        | [r] => .ok (.tcpRst (lo % 2 == 1) (TcpRstReason.ofCode r))
        | _ => .error .tcpRstBadLength
      else if st = stExperimental then .ok (.experimental lo rest)
      else .error (.unassignedSubtype st)
  | _ => .error .tooShort

/- RFC 8684 §3, verbatim:

   All MPTCP operations are signaled using optional TCP header fields.
   A single TCP option number ("Kind") has been assigned by IANA for
   MPTCP (see Section 7), and then individual messages will be
   determined by a "subtype", the values of which are also stored in an
   IANA registry (and are also listed in Section 7).  As with all TCP
   options, the Length field is specified in bytes and includes the
   2 bytes of Kind and Length.
-/
/-- The byte strings that are valid MPTCP options on a segment with these
flags. -/
def Valid (ctx : SegFlags) (opt : Bytes) : Prop := ∃ m, decode ctx opt = .ok m

/-! ## Sender obligations on the wire -/

/- RFC 8684 §3.1, verbatim:

   B:            The second bit, labeled "B", is an extensibility flag.
                 It MUST be set to 0 for current implementations.  This
                 flag will be used for an extensibility mechanism in a
                 future specification, and the impact of this flag will
                 be defined at a later date.  It is expected, but not
                 mandated, that this flag would be used as part of an
                 alternative security mechanism that does not require a
                 full version upgrade of the protocol but does require
                 redefining some elements of the handshake.  If
                 receiving a message with the "B" flag set to 1 and this
                 is not understood, then the MP_CAPABLE in this SYN MUST
                 be silently ignored, which triggers a fallback to
                 regular TCP; the sender is expected to retry with a
                 format compatible with this legacy specification.  Note
                 that the length of the MP_CAPABLE option, and the
                 meanings of bits "D" through "H", may be altered by
                 setting B=1.
-/
/-- Reserved bits the RFC says a sender MUST set to 0. `opt` is the whole
option.

* MP_CAPABLE: B MUST be 0 (§3.1) — already forced by `decode`.
* MP_JOIN SYN and SYN/ACK: the 3 reserved flag bits (§3.2).
* MP_JOIN ACK: the 12 reserved bits (§3.2).
* DSS: the reserved bits (§3.3: "MUST be set to 0").
* ADD_ADDR: the 3 unassigned flag bits (§3.4.1).
* MP_TCPRST: U, V, W (§3.6).

REMOVE_ADDR, MP_PRIO, MP_FAIL and MP_FASTCLOSE mark bits "(resvd)" or
"(reserved)" with no sender rule, so they are free here. -/
def senderReservedZero (ctx : SegFlags) (opt : Bytes) : Prop :=
  match opt with
  | _ :: _ :: b2 :: rest =>
    let st := b2.toNat / 16
    let lo := b2.toNat % 16
    (st = stJoin → ctx.syn = true → lo / 2 = 0) ∧
    (st = stJoin → ctx.syn = false → lo = 0 ∧ rest.head? = some 0) ∧
    (st = stDss → lo = 0 ∧ ∃ fl, rest.head? = some fl ∧ fl.toNat / 32 = 0) ∧
    (st = stAddAddr → lo / 2 = 0) ∧
    (st = stTcpRst → lo / 2 = 0)
  | _ => True

/- RFC 6824 §3.1, verbatim:

   C through H:  The remaining bits, labeled "C" through "H", are used
      for crypto algorithm negotiation.  Currently only the rightmost
      bit, labeled "H", is assigned.  Bit "H" indicates the use of HMAC-
      SHA1 (as defined in Section 3.2).  An implementation that only
      supports this method MUST set bit "H" to 1, and bits "C" through
      "G" to 0.
-/
/-- MP_CAPABLE sender rules on the flag octet (§3.1): this specification
defines only "H" (HMAC-SHA256), and "An implementation that only supports
this method MUST set bit 'H' to 1 and bits 'D' through 'G' to 0"; the responder
"responds with only 1 bit set", which for this specification is H; the
version field is 1 for this specification. The v0 key forms use HMAC-SHA1
and crypto bit H alone (RFC 6824 §3.1). Host negotiation below remains v1. -/
def capableSenderOk : Capable → Prop
  | .synV1 v f => v = 1 ∧ f.crypto = 1
  | .synAckV1 f _ => f.crypto = 1
  | .ackV1 f _ _ => f.crypto = 1
  | .ackDataV1 f _ _ _ _ => f.crypto = 1
  | .synV0 f _ | .synAckV0 f _ | .ackV0 f _ _ => f.crypto = 1

/- RFC 8684 §3.1, verbatim:

   B:            The second bit, labeled "B", is an extensibility flag.
                 It MUST be set to 0 for current implementations.  This
                 flag will be used for an extensibility mechanism in a
                 future specification, and the impact of this flag will
                 be defined at a later date.  It is expected, but not
                 mandated, that this flag would be used as part of an
                 alternative security mechanism that does not require a
                 full version upgrade of the protocol but does require
                 redefining some elements of the handshake.  If
                 receiving a message with the "B" flag set to 1 and this
                 is not understood, then the MP_CAPABLE in this SYN MUST
                 be silently ignored, which triggers a fallback to
                 regular TCP; the sender is expected to retry with a
                 format compatible with this legacy specification.  Note
                 that the length of the MP_CAPABLE option, and the
                 meanings of bits "D" through "H", may be altered by
                 setting B=1.
-/
/-- RFC 8684 §3.1, §3.3.3 and RFC 6824 §3.1: sender value restrictions
independent of negotiated connection state. -/
def senderValueOk : MptcpOption → Prop
  | .capable c => capableSenderOk c
  | .dss d => d.dataFin = true → ∃ m, d.mapping = some m ∧ m.dataLevelLength ≠ 0
  | _ => True

/- RFC 8684 §3.1, verbatim:

   The contents of the option are determined by the SYN and ACK flags of
   the packet, along with the option's Length field.  In Figure 4,
   "Sender" and "Receiver" refer to the sender or receiver of the TCP
   packet (which can be either host).
-/
/-- RFC 8684 §3.1, §3.2, §3.5 to §3.7: segment flags required by the
handshake, reset and failure option forms, independently of connection state. -/
def senderSegmentOk (ctx : SegFlags) : MptcpOption → Prop
  | .capable _ | .joinSyn .. | .joinSynAck .. | .joinAck .. => ctx.rst = false
  | .tcpRst .. => ctx.rst = true
  | .fastClose _ | .fail _ => ctx.syn = false ∧ (ctx.ack = true ∨ ctx.rst = true)
  | _ => True

/- RFC 8684 §3.3, verbatim:

   The "F" flag indicates "Data FIN".  If present, this means that this
   mapping covers the final data from the sender.  This is the
   connection-level equivalent of the FIN flag in single-path TCP.  A
   connection is not closed unless there has been a Data FIN exchange,
   an MP_FASTCLOSE (Section 3.5) message, or an implementation-specific
   connection-level send timeout.  The purpose of the Data FIN and the
   interactions between this flag, the subflow-level FIN flag, and the
   Data Sequence Mapping are described in Section 3.3.3.  The remaining
   reserved bits MUST be set to 0 by an implementation of this
   specification.
-/
/-- What a sender may emit for option value `m` on a segment with flags
`ctx`: any byte string that decodes to `m` and keeps the sender rules. The
choices left open are exactly the RFC's: reserved bits with no sender rule,
and "a" / "m" when "A" / "M" is clear. -/
def Encodes (ctx : SegFlags) (m : MptcpOption) (opt : Bytes) : Prop :=
  decode ctx opt = .ok m ∧ senderReservedZero ctx opt ∧ senderValueOk m ∧ senderSegmentOk ctx m


end MptcpSpec

end
