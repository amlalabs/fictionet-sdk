import WirePrelude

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

/-- The `w` low-order bytes of `n`, most significant first (network byte order). -/
def beBytes (w n : Nat) : Bytes :=
  (Wire.beBytes w n).map (fun b => ⟨b.bv⟩)

def be16 (x : UInt16) : Bytes := beBytes 2 x.toNat
def be32 (x : UInt32) : Bytes := beBytes 4 x.toNat
def be64 (x : UInt64) : Bytes := beBytes 8 x.toNat

def u16 (bs : Bytes) : UInt16 := UInt16.ofNat (beNat bs)
def u32 (bs : Bytes) : UInt32 := UInt32.ofNat (beNat bs)
def u64 (bs : Bytes) : UInt64 := UInt64.ofNat (beNat bs)

/-- Bit `i` of an octet, bit 0 being the least significant (rightmost in the
RFC figures). -/
def bit (b : UInt8) (i : Nat) : Bool := b.toNat / 2 ^ i % 2 == 1

/-! ## SHA-256 and HMAC-SHA256 (RFC 6234 §5.1, §6.2; RFC 2104 §2)

RFC 8684 §3.1 and §3.2 name SHA-256 [RFC6234] and HMAC [RFC2104]. They are
written out here so the token, IDSN and HMAC rules are complete statements. -/

namespace Sha256

def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def H0 : State :=
  { a := 0x6a09e667, b := 0xbb67ae85, c := 0x3c6ef372, d := 0xa54ff53a,
    e := 0x510e527f, f := 0x9b05688c, g := 0x1f83d9ab, h := 0x5be0cd19 }

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/- RFC 6234 §4, verbatim:

   The hash functions specified herein are used to compute a message
   digest for a message or data file that is provided as input.  The
   message or data file should be considered to be a bit string.  The
   length of the message is the number of bits in the message (the empty
   message has length 0).  If the number of bits in a message is a
   multiple of 8, for compactness we can represent the message in hex.
   The purpose of message padding is to make the total length of a
   padded message a multiple of 512 for SHA-224 and SHA-256 or a
   multiple of 1024 for SHA-384 and SHA-512.
-/
/-- RFC 6234 §4.1: append 0x80, zeros, and the 64-bit message length in bits,
so the padded length is a multiple of 64 octets. -/
def pad (msg : Bytes) : Bytes :=
  msg ++ [0x80] ++ List.replicate ((119 - msg.length % 64) % 64) 0 ++ beBytes 8 (msg.length * 8)

def blocks : Nat → Bytes → List Bytes
  | 0, _ => []
  | fuel + 1, l => if l.isEmpty then [] else l.take 64 :: blocks fuel (l.drop 64)

def schedule (block : Bytes) : Array UInt32 :=
  let w16 := (List.range 16).map fun i => u32 ((block.drop (4 * i)).take 4)
  (List.range 48).foldl
    (fun (w : Array UInt32) t =>
      let i := t + 16
      let x := w.getD (i - 15) 0
      let y := w.getD (i - 2) 0
      let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
      let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
      w.push (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1))
    w16.toArray

def round (s : State) (kt wt : UInt32) : State :=
  let S1 := rotr s.e 6 ^^^ rotr s.e 11 ^^^ rotr s.e 25
  let ch := (s.e &&& s.f) ^^^ ((~~~ s.e) &&& s.g)
  let t1 := s.h + S1 + ch + kt + wt
  let S0 := rotr s.a 2 ^^^ rotr s.a 13 ^^^ rotr s.a 22
  let maj := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  { a := t1 + S0 + maj, b := s.a, c := s.b, d := s.c,
    e := s.d + t1, f := s.e, g := s.f, h := s.g }

def compress (s : State) (block : Bytes) : State :=
  let w := schedule block
  let r := (List.range 64).foldl (fun st t => round st (K.getD t 0) (w.getD t 0)) s
  { a := s.a + r.a, b := s.b + r.b, c := s.c + r.c, d := s.d + r.d,
    e := s.e + r.e, f := s.f + r.f, g := s.g + r.g, h := s.h + r.h }

end Sha256

/- RFC 6234 §6.2, verbatim:

   SHA-224 and SHA-256 perform identical processing on message blocks
   and differ only in how H(0) is initialized and how they produce their
   final output.  They may be used to hash a message, M, having a length
   of L bits, where 0 <= L < 2^64.  The algorithm uses (1) a message
   schedule of sixty-four 32-bit words, (2) eight working variables of
   32 bits each, and (3) a hash value of eight 32-bit words.
-/
/-- SHA-256 digest (32 octets) of a message. -/
def sha256 (msg : Bytes) : Bytes :=
  let p := Sha256.pad msg
  let s := (Sha256.blocks p.length p).foldl Sha256.compress Sha256.H0
  be32 s.a ++ be32 s.b ++ be32 s.c ++ be32 s.d ++ be32 s.e ++ be32 s.f ++ be32 s.g ++ be32 s.h

/- RFC 2104 §2, verbatim:

   We define two fixed and different strings ipad and opad as follows
   (the 'i' and 'o' are mnemonics for inner and outer):

                    H(K XOR opad, H(K XOR ipad, text))
-/
/-- HMAC-SHA256 (RFC 2104 §2, block size B = 64). -/
def hmacSha256 (key msg : Bytes) : Bytes :=
  let k := if key.length > 64 then sha256 key else key
  let k0 := k ++ List.replicate (64 - k.length) 0
  let ipad := k0.map (· ^^^ 0x36)
  let opad := k0.map (· ^^^ 0x5c)
  sha256 (opad ++ sha256 (ipad ++ msg))

/-! Known-answer checks of the two primitives (FIPS 180-2 / RFC 6234 and
RFC 4231 test case 1). They are evaluated when the file builds. -/

def hexOf (bs : Bytes) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d.getD (b.toNat / 16) '0', d.getD (b.toNat % 16) '0'])

#guard hexOf (sha256 "abc".toUTF8.toList) ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hexOf (sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.toList) ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hexOf (hmacSha256 (List.replicate 20 0x0b) "Hi There".toUTF8.toList) ==
  "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"

/-! ## Option framing (RFC 8684 §3, §7.1, §7.2) -/

/- RFC 8684 §1, verbatim:

   Multipath TCP (MPTCP) is a set of extensions to regular TCP [RFC0793]
   to provide a Multipath TCP service [RFC6182], which enables a
   transport connection to operate across multiple paths simultaneously.
   This document presents the protocol changes required to add multipath
   capability to TCP -- specifically, those for signaling and setting up
   multiple paths ("subflows"), managing these subflows, reassembly of
   data, and termination of sessions.  This is not the only information
   required to create a Multipath TCP implementation, however.  This
   document is complemented by three others:
-/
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

def IpAddr.bytes : IpAddr → Bytes
  | .v4 o => o
  | .v6 o => o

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

def TcpRstReason.code : TcpRstReason → UInt8
  | .unspecified => 0
  | .mptcpSpecific => 1
  | .lackOfResources => 2
  | .adminProhibited => 3
  | .tooMuchOutstandingData => 4
  | .unacceptablePerformance => 5
  | .middleboxInterference => 6
  | .other c => c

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

/- RFC 8684 §3, verbatim:

   The remaining options, however, are signals that do not need to be on
   a specific packet, such as those for signaling additional addresses.
   While an implementation may desire to send MPTCP options as soon as
   possible, it may not be possible to combine all desired options (both
   those for MPTCP and for regular TCP, such as SACK (selective
   acknowledgment) [RFC2018]) on a single packet.  Therefore, an
   implementation may choose to send duplicate ACKs containing the
   additional signaling information.  This changes the semantics of a
   duplicate ACK; these are usually only sent as a signal of a lost
   segment [RFC5681] in regular TCP.  Therefore, an MPTCP implementation
   receiving a duplicate ACK that contains an MPTCP option MUST NOT
   treat it as a signal of congestion.  Additionally, an MPTCP
   implementation SHOULD NOT send more than two duplicate ACKs in a row
   for the purposes of sending MPTCP options alone, in order to ensure
   that no middleboxes misinterpret this as a sign of congestion.
-/
/- RFC 9293 §3.1, verbatim:

     The number of 32-bit words in the TCP header.  This indicates where
     the data begins.  The TCP header (even one including options) is an
     integer multiple of 32 bits long.

   Options:  [TCP Option]; size(Options) == (DOffset-5)*32; present only
     when DOffset > 5.  Note that this size expression also includes any
     padding trailing the actual options present.
-/
/-- RFC 8684 §3: multiple options compete with regular TCP options for header
space. RFC 9293 §3.1 permits at most 40 option octets including padding.
The RFC specifies no generic ordering or uniqueness restriction on MPTCP
subtypes; the per-message and mapping consistency rules still apply. -/
def EncodesOptions (ctx : SegFlags) (values : List MptcpOption) (wire : List Bytes)
    (otherOptionsAndPadding : Bytes) : Prop :=
  values.length = wire.length ∧ (∀ p ∈ values.zip wire, Encodes ctx p.1 p.2) ∧
    (wire.map List.length).sum + otherOptionsAndPadding.length ≤ 40 ∧
    ((wire.map List.length).sum + otherOptionsAndPadding.length) % 4 = 0

/- RFC 8684 §3.4.2, verbatim:

                        1                   2                   3
    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
   +---------------+---------------+-------+-------+---------------+
   |     Kind      |Length = 3 + n |Subtype|(resvd)|   Address ID  | ...
   +---------------+---------------+-------+-------+---------------+
                              (followed by n-1 Address IDs, if required)
-/
/-- RFC 8684 section 3.4.2: every admitted identifier list has an encoding
within the TCP option limit, with no identifier silently discarded. -/
theorem removeAddr_encodes (ctx : SegFlags) (ids : Bytes) (nonempty : ids ≠ [])
    (fits : ids.length ≤ 37) :
    Encodes ctx (.removeAddr ids) ([30, UInt8.ofNat (ids.length + 3), 0x40] ++ ids) := by
  have hspace : ¬ 40 < ids.length + 3 := by omega
  have hone : 1 ≤ ids.length := by cases ids <;> simp_all
  simp [Encodes, decode, hspace, hone, Nat.add_comm, Nat.add_left_comm,
    mptcpKind, stCapable, stJoin, stDss, stAddAddr, stRemoveAddr,
    senderReservedZero, stTcpRst, senderValueOk, senderSegmentOk]
  omega

/-! ## Keys, tokens and IDSNs (§3.1) -/

/- RFC 8684 §3.1, verbatim:

   The selection of the authentication algorithm also impacts the
   algorithm used to generate the token and the IDSN.  In this
   specification, with only the SHA-256 algorithm (bit "H") specified
   and selected, the token MUST be a truncated (most significant
   32 bits) SHA-256 hash [RFC6234] of the key.  A different, 64-bit
   truncation (the least significant 64 bits) of the SHA-256 hash of the
   key MUST be used as the IDSN.  Note that the key MUST be hashed in
   network byte order.  Also note that the "least significant" bits MUST
   be the rightmost bits of the SHA-256 digest, as per [RFC6234].
   Future specifications of the use of the crypto bits may choose to
   specify different algorithms for token and IDSN generation.
-/
/-- §3.1: with HMAC-SHA256 selected, the token MUST be the most significant
32 bits of SHA-256 of the key, the key hashed in network byte order. -/
def token (key : UInt64) : UInt32 := u32 ((sha256 (be64 key)).take 4)

/- RFC 8684 §3.1, verbatim:

   The IDSN on an MPTCP connection is generated from the key.  The
   algorithm for IDSN generation is also determined from the negotiated
   authentication algorithm.  In this specification, with only the
   SHA-256 algorithm specified and selected, the IDSN of a host MUST be
   the least significant 64 bits of the SHA-256 hash of its key, i.e.,
   IDSN-A = Hash(Key-A) and IDSN-B = Hash(Key-B).  This deterministic
   generation of the IDSN allows a receiver to ensure that there are no
   gaps in sequence space at the start of the connection.  The SYN with
   MP_CAPABLE occupies the first octet of data sequence space, although
   this does not need to be acknowledged at the connection level until
   the first data is sent (see Section 3.3).
-/
/-- §3.1, §3.3.1: the IDSN MUST be the least significant (rightmost) 64 bits
of SHA-256 of the key. -/
def idsn (key : UInt64) : UInt64 := u64 ((sha256 (be64 key)).drop 24)

/- RFC 8684 §3.2, verbatim:

   The key for the HMAC algorithm, in the case of the message
   transmitted by Host A, will be Key-A followed by Key-B; and in the
   case of Host B, Key-B followed by Key-A.  These are the keys that
   were exchanged in the original MP_CAPABLE handshake.  The "message"
   for the HMAC algorithm in each case is the concatenations of random
   numbers for each host (denoted by R): for Host A, R-A followed by
   R-B; and for Host B, R-B followed by R-A.
-/
/-- §3.2: HMAC with key (own key ++ peer key) over (own nonce ++ peer nonce).
HMAC-A = HMAC(Key-A + Key-B, R-A + R-B); HMAC-B = HMAC(Key-B + Key-A, R-B + R-A). -/
def joinHmac (ownKey peerKey : UInt64) (ownNonce peerNonce : UInt32) : Bytes :=
  hmacSha256 (be64 ownKey ++ be64 peerKey) (be32 ownNonce ++ be32 peerNonce)

/- RFC 8684 §3.2, verbatim:

   An HMAC is sent by both hosts -- by the initiator (Host A) in the
   third packet (the ACK) and by the responder (Host B) in the second
   packet (the SYN/ACK).  Doing the HMAC exchange at this stage allows
   both hosts to have first exchanged random data (in the first two SYN
   packets) that is used as the "message".  This specification defines
   that HMAC as defined in [RFC2104] is used, along with the SHA-256
   hash algorithm [RFC6234], and that the output is truncated to the
   leftmost 160 bits (20 octets).  Due to option space limitations, the
   HMAC included in the SYN/ACK is truncated to the leftmost 64 bits,
   but this is acceptable, since random numbers are used; thus, an
   attacker only has one chance to correctly guess the HMAC that matches
   the random number previously sent by the peer (if the HMAC is
   incorrect, the TCP connection is closed, so a new MP_JOIN negotiation
   with a new random number is required).
-/
/-- §3.2: the SYN/ACK carries the leftmost 64 bits of HMAC-B. -/
def joinSynAckHmac (keyB keyA : UInt64) (nonceB nonceA : UInt32) : UInt64 :=
  u64 ((joinHmac keyB keyA nonceB nonceA).take 8)

/- RFC 8684 §3.2, verbatim:

   An HMAC is sent by both hosts -- by the initiator (Host A) in the
   third packet (the ACK) and by the responder (Host B) in the second
   packet (the SYN/ACK).  Doing the HMAC exchange at this stage allows
   both hosts to have first exchanged random data (in the first two SYN
   packets) that is used as the "message".  This specification defines
   that HMAC as defined in [RFC2104] is used, along with the SHA-256
   hash algorithm [RFC6234], and that the output is truncated to the
   leftmost 160 bits (20 octets).  Due to option space limitations, the
   HMAC included in the SYN/ACK is truncated to the leftmost 64 bits,
   but this is acceptable, since random numbers are used; thus, an
   attacker only has one chance to correctly guess the HMAC that matches
   the random number previously sent by the peer (if the HMAC is
   incorrect, the TCP connection is closed, so a new MP_JOIN negotiation
   with a new random number is required).
-/
/-- §3.2: the ACK carries the leftmost 160 bits (20 octets) of HMAC-A. -/
def joinAckHmac (keyA keyB : UInt64) (nonceA nonceB : UInt32) : Bytes :=
  (joinHmac keyA keyB nonceA nonceB).take 20

/- RFC 8684 §1.3, verbatim:

   Subflow:  A flow of TCP segments operating over an individual path,
      which forms part of a larger MPTCP connection.  A subflow is
      started and terminated similarly to a regular TCP connection.
-/
/-- RFC 8684 §3.2: TCP's five-tuple, with the protocol fixed to TCP. -/
structure SubflowTuple where
  localAddress : IpAddr
  remoteAddress : IpAddr
  localPort : UInt16
  remotePort : UInt16
  deriving DecidableEq, Repr

/-! ## DSS (§3.3) -/

/- RFC 8684 §3.3.3, verbatim:

   The DATA_FIN is signaled by setting the "F" flag in the DSS option
   (Figure 9) to 1.  A DATA_FIN occupies 1 octet (the final octet) of
   the connection-level sequence space.  Note that the DATA_FIN is
   included in the Data-Level Length but not at the subflow level: for
   example, a segment with a DSN value of 80 and a Data-Level Length of
   11, with DATA_FIN set, would map 10 octets from the subflow into data
   sequence space 80-89, and the DATA_FIN would be DSN 90; therefore,
   this segment, including DATA_FIN, would be acknowledged with a
   DATA_ACK of 91.
-/
/-- The octets of subflow data a mapping covers: the Data-Level Length minus
the DATA_FIN octet, which is in the Data-Level Length but not at the subflow
level (§3.3.3). -/
def subflowLength (m : Mapping) (dataFin : Bool) : Nat :=
  m.dataLevelLength.toNat - (if dataFin then 1 else 0)

def SeqField.wide : SeqField → Bool
  | .short _ => false
  | .long _ => true

def SeqField.low32 : SeqField → Nat
  | .short v => v.toNat
  | .long v => v.toNat % 2 ^ 32

/- RFC 9293 §3.1, verbatim:

     The checksum field is the 16-bit ones' complement of the ones'
     complement sum of all 16-bit words in the header and text.  The
     checksum computation needs to ensure the 16-bit alignment of the
     data being summed.  If a segment contains an odd number of header
     and text octets, alignment can be achieved by padding the last
     octet with zeros on its right to form a 16-bit word for checksum
     purposes.  The pad is not transmitted as part of the segment.
     While computing the checksum, the checksum field itself is replaced
     with zeros.
-/
/-- Ones'-complement sum of 16-bit big-endian words, an odd final octet padded
with zero (RFC 793 checksum arithmetic). The result is < 2^16. -/
def onesSum (bs : Bytes) : Nat :=
  let n := (Wire.words16 (bs.map (fun b => ⟨b.toBitVec⟩))).sum
  if n = 0 then 0 else (n - 1) % 65535 + 1

/- RFC 8684 §3.3.1, verbatim:

                          1                   2                   3
      0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
     +--------------------------------------------------------------+
     |                                                              |
     |                Data Sequence Number (8 octets)               |
     |                                                              |
     +--------------------------------------------------------------+
     |              Subflow Sequence Number (4 octets)              |
     +-------------------------------+------------------------------+
     |  Data-Level Length (2 octets) |        Zeros (2 octets)      |
     +-------------------------------+------------------------------+

                 Figure 10: Pseudo-Header for DSS Checksum

   Note that the data sequence number used in the pseudo-header is
   always the 64-bit value, irrespective of what length is used in the
   DSS option itself.  The standard TCP checksum algorithm has been
   chosen, since it will be calculated anyway for the TCP subflow, and
   if calculated first over the data before adding the pseudo-headers,
   it only needs to be calculated once.  Furthermore, since the TCP
   checksum is additive, the checksum for a DSN_MAP can be constructed
   by simply adding together the checksums for the data of each
   constituent TCP segment and adding the checksum for the DSS
   pseudo-header.
-/
/-- §3.3.1 Figure 10: the pseudo-header, the DSN always as 64 bits. -/
def pseudoHeader (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) : Bytes :=
  be64 dsn64 ++ be32 ssn ++ be16 dll ++ [0, 0]

/- RFC 8684 §3.3.1, verbatim:

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.
-/
/- RFC 9293 §3.1, verbatim:

     The checksum field is the 16-bit ones' complement of the ones'
     complement sum of all 16-bit words in the header and text.  The
     checksum computation needs to ensure the 16-bit alignment of the
     data being summed.  If a segment contains an odd number of header
     and text octets, alignment can be achieved by padding the last
     octet with zeros on its right to form a 16-bit word for checksum
     purposes.  The pad is not transmitted as part of the segment.
     While computing the checksum, the checksum field itself is replaced
     with zeros.
-/
/-- §3.3.1: the DSS checksum is the standard TCP checksum (ones' complement of
the ones'-complement sum) over the pseudo-header and the data the mapping
covers. -/
def dssChecksum (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) (data : Bytes) : UInt16 :=
  UInt16.ofNat (65535 - onesSum (pseudoHeader dsn64 ssn dll ++ data))

/- RFC 8684 §3.3.1, verbatim:

   The checksum algorithm used is the standard TCP checksum [RFC0793],
   operating over the data covered by this mapping, along with a
   pseudo-header as shown in Figure 10.
-/
/-- RFC 8684 §3.3.1: a receiver's checksum test is the ones'-complement sum
over pseudo-header, checksum and data. The checksum is an aligned 16-bit word;
only the final data octet is padded when the payload has odd length.
What a receiver must do when it fails is `ChecksumFailureHandled`. -/
def dssChecksumValid (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) (data : Bytes)
    (cs : UInt16) : Prop :=
  onesSum (pseudoHeader dsn64 ssn dll ++ be16 cs ++ data) = 65535

/-- RFC 8684 §3.3.1: checksum verification is a decidable arithmetic test. -/
instance (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) (data : Bytes) (cs : UInt16) :
    Decidable (dssChecksumValid dsn64 ssn dll data cs) :=
  inferInstanceAs (Decidable (onesSum (pseudoHeader dsn64 ssn dll ++ be16 cs ++ data) = 65535))

-- RFC 8684 §3.3.1: odd and even payloads verify, and corruption fails.
#guard decide (dssChecksumValid 0 1 1 [0x12] (dssChecksum 0 1 1 [0x12]))
#guard decide (dssChecksumValid 0 1 2 [0x12, 0x34] (dssChecksum 0 1 2 [0x12, 0x34]))
#guard !decide (dssChecksumValid 0 1 1 [0x13] (dssChecksum 0 1 1 [0x12]))

/- RFC 8684 §3.2, verbatim:

   If the token is accepted at Host B but the HMAC returned to Host A
   does not match the one expected, Host A MUST close the subflow with a
   TCP RST.  In this and all subsequent cases of sending a RST as
   described in this section, the sender SHOULD send an MP_TCPRST option
   (Section 3.6) on this RST packet with the reason code for an "MPTCP-
   specific error".
-/
/-- §3.3: a checksum present without having been negotiated, or absent when
negotiated: the receiver MUST close the subflow with a RST (an MP_TCPRST
"MPTCP-specific error" is a SHOULD). Applies equally to MP_CAPABLE data parameters,
which are semantically equivalent (§3.1). Returns whether the mapping is
consistent with the negotiation. -/
def checksumPresenceOk (negotiated : Bool) (m : Mapping) : Bool :=
  m.checksum.isSome == negotiated

/- RFC 8684 §3.4.1, verbatim:

   The Truncated HMAC parameter present in this option is the rightmost
   64 bits of an HMAC, negotiated and calculated in the same way as for
   MP_JOIN as described in Section 3.2.  For this specification of
   MPTCP, as there is only one hash algorithm option specified, this
   will be HMAC as defined in [RFC2104], using the SHA-256 hash
   algorithm [RFC6234].  In the same way as for MP_JOIN, the key for the
   HMAC algorithm, in the case of the message transmitted by Host A,
   will be Key-A followed by Key-B, and in the case of Host B, Key-B
   followed by Key-A.  These are the keys that were exchanged in the
   original MP_CAPABLE handshake.  The message for the HMAC is the
   Address ID, IP address, and port that precede the HMAC in the
   ADD_ADDR option.  If the port is not present in the ADD_ADDR option,
   the HMAC message will nevertheless include 2 octets of value zero.
   The rationale for the HMAC is to prevent unauthorized entities from
   injecting ADD_ADDR signals in an attempt to hijack a connection.
   Note that, additionally, the presence of this HMAC prevents the
   address from being changed in flight unless the key is known by an
   intermediary.  If a host receives an ADD_ADDR option for which it
   cannot validate the HMAC, it SHOULD silently ignore the option.
-/
/-- §3.4.1: the ADD_ADDR HMAC is the rightmost 64 bits of HMAC-SHA256 with key
(sender's key ++ receiver's key) over Address ID, address and port; with no
port, the message still has 2 zero octets. -/
def addAddrHmac (senderKey receiverKey : UInt64) (addrId : UInt8) (addr : IpAddr)
    (port : Option UInt16) : UInt64 :=
  let msg := [addrId] ++ addr.bytes ++ (match port with | some p => be16 p | none => [0, 0])
  u64 ((hmacSha256 (be64 senderKey ++ be64 receiverKey) msg).drop 24)

/-! ## RFC examples and rejected inputs -/
namespace Examples

private def noChecksum : FlagsV1 := ⟨false, false, 1⟩

-- RFC 8684 section 3.3.3: DSN 80, length 11 with DATA_FIN. Figure 9
-- carries a full DSN and no checksum here. The resulting DATA_FIN and Data
-- ACK numbers are `dataFinDsn` and `dataFinAck` in MptcpProtocolRules.
private def finMapping : Mapping := ⟨.long 80, 1, 11, none⟩

example : decode ⟨false, true, false⟩
    [30, 18, 0x20, 0x1c, 0, 0, 0, 0, 0, 0, 0, 80, 0, 0, 0, 1, 0, 11] =
    .ok (.dss ⟨none, some finMapping, true⟩) := by rfl

-- RFC 6824 section 3.1 Figure 4: the SYN carries one key in v0;
-- RFC 8684 section 3.1 Figure 4: the v1 SYN carries no key.
example : decode ⟨true, false, false⟩
    [30, 12, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] =
    .ok (.capable (.synV0 ⟨false, 1⟩ 1)) := by rfl

example : decode ⟨true, false, false⟩ [30, 4, 1, 1] =
    .ok (.capable (.synV1 1 noChecksum)) := by rfl

-- Rejected inputs: wrong kind, truncated option, no crypto proposal,
-- unsupported extensibility, JOIN on the wrong handshake leg, and
-- checksum corruption. These exercise the real decoder and checksum.
example : decode ⟨true, false, false⟩ [29, 4, 1, 1] = .error .notMptcpKind := by rfl
example : decode ⟨true, false, false⟩ [30, 5, 1, 1] = .error .lengthFieldMismatch := by rfl
example : decode ⟨true, false, false⟩ [30, 4, 1, 0] = .error .capableNoCrypto := by rfl
example : decode ⟨true, false, false⟩ [30, 4, 1, 0x41] =
    .error (.capableExtensibility 1) := by rfl
example : decode ⟨false, true, false⟩
    [30, 12, 0x10, 0, 0, 0, 0, 2, 0, 0, 0, 3] = .error .joinBadLength := by rfl
example : dssChecksumValid 0 1 1 [0x12] (dssChecksum 0 1 1 [0x12]) := by decide
example : ¬ dssChecksumValid 0 1 1 [0x13] (dssChecksum 0 1 1 [0x12]) := by decide

end Examples

/-! ## An option fits the option area -/

/- RFC 9293 §3.1, verbatim:

     The number of 32-bit words in the TCP header.  This indicates where
     the data begins.  The TCP header (even one including options) is an
     integer multiple of 32 bits long.

   Options:  [TCP Option]; size(Options) == (DOffset-5)*32; present only
     when DOffset > 5.  Note that this size expression also includes any
     padding trailing the actual options present.
-/
/-- An accepted option fits the TCP option area: at most 40 octets
(RFC 9293 §3.1, `DecodeError.optionTooLong`). -/
theorem decode_length {ctx : SegFlags} {b : Bytes} {m : MptcpOption}
    (h : decode ctx b = .ok m) : b.length ≤ 40 := by
  unfold decode at h
  split at h
  next k len b2 rest =>
    by_cases h1 : k.toNat ≠ mptcpKind
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at h; cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
    by_cases h2 : len.toNat ≠ (k :: len :: b2 :: rest).length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at h; cases h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
    by_cases h3 : (k :: len :: b2 :: rest).length > 40
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at h; cases h
    omega
  next => cases h

namespace Examples

-- RFC 8684 §3.1 Figure 4: the v1 SYN with H alone keeps every sender rule.
example : Encodes ⟨true, false, false⟩ (.capable (.synV1 1 ⟨false, false, 1⟩)) [30, 4, 1, 1] := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp [senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst]
  · simp [senderValueOk, capableSenderOk]

-- §3.3: a DSS with a reserved flag bit set is read, but no sender writes it.
example : decode ⟨false, true, false⟩ [30, 4, 0x20, 0x20] = .ok (.dss {}) := by rfl
example : ¬ Encodes ⟨false, true, false⟩ (.dss {}) [30, 4, 0x20, 0x20] := by
  rintro ⟨_, hr, _, _⟩
  simp [senderReservedZero, stJoin, stDss, stAddAddr, stTcpRst] at hr

-- §3.3.3: DATA_FIN without a mapping is read, but no sender writes it.
example : decode ⟨false, true, false⟩ [30, 4, 0x20, 0x10] = .ok (.dss { dataFin := true }) := by
  rfl
example : ¬ Encodes ⟨false, true, false⟩ (.dss { dataFin := true }) [30, 4, 0x20, 0x10] := by
  rintro ⟨_, _, hv, _⟩
  simp [senderValueOk] at hv

end Examples

end MptcpSpec
