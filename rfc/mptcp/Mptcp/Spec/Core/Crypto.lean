import Mptcp.Spec.Core

section

namespace MptcpSpec

/-- The `w` low-order bytes of `n`, most significant first (network byte order). -/
def beBytes (w n : Nat) : Bytes :=
  (Wire.beBytes w n).map (fun b => ⟨b.bv⟩)

def be16 (x : UInt16) : Bytes := beBytes 2 x.toNat
def be32 (x : UInt32) : Bytes := beBytes 4 x.toNat
def be64 (x : UInt64) : Bytes := beBytes 8 x.toNat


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

def IpAddr.bytes : IpAddr → Bytes
  | .v4 o => o
  | .v6 o => o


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
end Examples
namespace Examples
end Examples


end MptcpSpec

end
