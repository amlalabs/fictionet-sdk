/-!
# MPTCP option specification

Written from the RFC text alone, independent of any implementation:

* RFC 8684 (Multipath TCP v1), Section 3 and the registries of Section 7.
* RFC 6824 (Multipath TCP v0), Section 3.1: the MP_CAPABLE key forms.

## What this file states

* `decode`: exactly which byte strings are valid MPTCP options (TCP option
  kind 30), what each one means (every field), and which inputs are rejected,
  with which `DecodeError`. Several option forms depend on the SYN and ACK
  flags of the segment that carries them (RFC 8684 §3.1, §3.2), so `decode`
  takes those flags.
* `Encodes`: what a sender may put on the wire for a given option value. It is
  a relation, because the RFC leaves some bits free (reserved bits it gives no
  sender rule for; the "a" and "m" flags of DSS when "A" or "M" is clear).
* The cryptography the options carry: SHA-256 and HMAC-SHA256 (RFC 6234 /
  RFC 2104), the token and IDSN of a key (§3.1), the MP_JOIN HMACs (§3.2), the
  ADD_ADDR HMAC (§3.4.1), and the DSS checksum (§3.3.1).
* The protocol rules that relate options to each other and to the segment
  that carries them: MP_CAPABLE negotiation (§3.1), MP_JOIN authentication and
  the replies it requires (§3.2), DSS mapping and Data ACK rules (§3.3),
  ADD_ADDR / REMOVE_ADDR (§3.4), MP_FASTCLOSE (§3.5), MP_TCPRST (§3.6),
  MP_FAIL and fallback (§3.7), and the error table (§3.8). Where the RFC gives
  the implementation a choice, the rule is a relation listing every allowed
  answer.

## Left out, with reasons

* MPTCP v0 (RFC 6824) beyond the MP_CAPABLE key forms: the task scope names
  only those forms. v0 MP_JOIN, DSS, ADD_ADDR (with its v0 IPVer field),
  MP_PRIO (with its v0 AddrID), the HMAC-SHA1 token and IDSN derivation of v0,
  and the v0 handshake are obsolete (RFC 8684 obsoletes RFC 6824) and outside
  that scope.
* MP_CAPABLE layouts with B = 1: §3.1 says the length and the meaning of bits
  D through H "may be altered by setting B=1" by a future specification, so no
  layout exists to state. A receiver that does not understand B = 1 must ignore
  the option; `decode` returns `capableExtensibility`.
* MP_EXPERIMENTAL (subtype 0xf) contents: §7.2 reserves it for private
  experiments and defines no layout; `decode` returns the raw payload.
* Connection-level buffer and window management (§3.3.4 to §3.3.7: shared
  receive window, right-edge rule, send-buffer freeing, retransmission,
  congestion control), subflow policy (§3.3.8 beyond the B flag), heuristics
  (§3.9), and the connection state machine (Appendix D): these constrain host
  state over time, not the option grammar or the option exchanges this spec
  covers, and they need a model of TCP subflow state that belongs to the TCP
  spec.
* The Urgent Pointer rule of §3.3.1 ("MUST NOT use the Urgent Pointer to
  interrupt an existing mapping"): it constrains the TCP header's URG field,
  not an MPTCP option, and belongs with the TCP spec.
* Key generation quality (§3.1 "hard to guess", RFC 4086) and nonce quality
  (§3.2): these are properties of a random source, not of bytes on the wire.
  Key uniqueness across a host's current connections is stated
  (`keyUniqueAcross`).
* SHOULD-level advice (two duplicate ACKs, keepalive before REMOVE_ADDR, etc.)
  is not stated as a requirement, except where §3.8 or the text attaches a MUST.
-/

namespace MptcpSpec

/-! ## Bytes and integers -/

abbrev Bytes := List UInt8

/-- Big-endian (network byte order) value of a byte string. -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The `w` low-order bytes of `n`, most significant first (network byte order). -/
def beBytes (w n : Nat) : Bytes :=
  (List.range w).reverse.map fun i => UInt8.ofNat (n / 256 ^ i % 256)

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

/-- SHA-256 digest (32 octets) of a message. -/
def sha256 (msg : Bytes) : Bytes :=
  let p := Sha256.pad msg
  let s := (Sha256.blocks p.length p).foldl Sha256.compress Sha256.H0
  be32 s.a ++ be32 s.b ++ be32 s.c ++ be32 s.d ++ be32 s.e ++ be32 s.f ++ be32 s.g ++ be32 s.h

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

/-- §7.1: the TCP option kind assigned to MPTCP. -/
def mptcpKind : Nat := 30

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

/-- The TCP header flags of the segment that carries the option. MP_CAPABLE
(§3.1) and MP_JOIN (§3.2) have different forms on SYN, SYN/ACK and ACK. -/
structure SegFlags where
  syn : Bool
  ack : Bool
  rst : Bool
  deriving DecidableEq, Repr

/-! ## Decoded option values -/

/-- MP_CAPABLE v1 flags (RFC 8684 §3.1, Table 3). Bit "B" is not a field: a
decoded option always has B = 0 (B = 1 is `capableExtensibility`). -/
structure FlagsV1 where
  /-- "A": checksum required. -/
  checksumRequired : Bool
  /-- "C": the sender will not accept additional subflows to the source
  address and port; the receiver MUST NOT try to open any toward them. -/
  noNewSubflowsToSource : Bool
  /-- Bits "D" through "H" as a 5-bit number, "H" (HMAC-SHA256) being bit 0. -/
  crypto : Nat
  deriving DecidableEq, Repr

/-- MP_CAPABLE v0 flags (RFC 6824 §3.1). Bits "C" through "H" are the crypto
bits in v0, "H" (HMAC-SHA1) being bit 0. -/
structure FlagsV0 where
  checksumRequired : Bool
  crypto : Nat
  deriving DecidableEq, Repr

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

/-- A sequence number field that is either 4 or 8 octets on the wire
(§3.3: flags "a" and "m"). -/
inductive SeqField where
  | short (v : UInt32)
  | long (v : UInt64)
  deriving DecidableEq, Repr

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

/-- §3.3, Figure 9. -/
structure Dss where
  dataAck : Option SeqField
  mapping : Option Mapping
  /-- Flag "F": DATA_FIN. -/
  dataFin : Bool
  deriving DecidableEq, Repr

/-- §3.4.1: IPv4 (4 octets) or IPv6 (16 octets), told apart by the length. -/
inductive IpAddr where
  | v4 (octets : Bytes)
  | v6 (octets : Bytes)
  deriving DecidableEq, Repr

def IpAddr.bytes : IpAddr → Bytes
  | .v4 o => o
  | .v6 o => o

/-- §3.4.1, Figure 12. -/
structure AddAddr where
  /-- Flag "E": this is the echo of a received ADD_ADDR. -/
  echo : Bool
  addrId : UInt8
  addr : IpAddr
  port : Option UInt16
  /-- Present iff E = 0. -/
  truncHmac : Option UInt64
  deriving DecidableEq, Repr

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
  /-- Subtype 0x9 to 0xe: unassigned (§7.2). -/
  | unassignedSubtype (subtype : Nat)
  /-- MP_CAPABLE on a segment that is none of SYN, SYN/ACK, ACK (§3.1). -/
  | capableBadSegment
  /-- MP_CAPABLE with a version this spec defines no layout for on this
  segment (§3.1: only v1 and the v0 forms of RFC 6824). -/
  | capableUnsupportedVersion (version : Nat)
  /-- MP_CAPABLE with B = 1 (§3.1): not understood, the option MUST be
  silently ignored, which triggers a fallback to regular TCP. -/
  | capableExtensibility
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
    else if bit fl 6 then .error .capableExtensibility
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

/-- Decode one MPTCP option: `opt` is the whole TCP option, Kind and Length
included (§3, Figure 3). -/
def decode (ctx : SegFlags) (opt : Bytes) : Except DecodeError MptcpOption :=
  match opt with
  | k :: len :: b2 :: rest =>
    if k.toNat ≠ mptcpKind then .error .notMptcpKind
    else if len.toNat ≠ opt.length then .error .lengthFieldMismatch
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

/-- The byte strings that are valid MPTCP options on a segment with these
flags. -/
def Valid (ctx : SegFlags) (opt : Bytes) : Prop := ∃ m, decode ctx opt = .ok m

/-! ## Sender obligations on the wire -/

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

/-- MP_CAPABLE sender rules on the flag octet (§3.1): this specification
defines only "H" (HMAC-SHA256), and "an implementation that only supports
this method MUST set bit H to 1 and bits D through G to 0"; the responder
"responds with only 1 bit set", which for this specification is H; the
version field is 1 for this specification. A host that attempts v0
(RFC 6824 §3.1) sets H (HMAC-SHA1) and C..G to 0 for the same reason. -/
def capableSenderOk : Capable → Prop
  | .synV1 v f => v = 1 ∧ f.crypto = 1
  | .synAckV1 f _ => f.crypto = 1
  | .ackV1 f _ _ => f.crypto = 1
  | .ackDataV1 f _ _ _ _ => f.crypto = 1
  | .synV0 f _ => f.crypto = 1
  | .synAckV0 f _ => f.crypto = 1
  | .ackV0 f _ _ => f.crypto = 1

def senderValueOk : MptcpOption → Prop
  | .capable c => capableSenderOk c
  | _ => True

/-- What a sender may emit for option value `m` on a segment with flags
`ctx`: any byte string that decodes to `m` and keeps the sender rules. The
choices left open are exactly the RFC's: reserved bits with no sender rule,
and "a" / "m" when "A" / "M" is clear. -/
def Encodes (ctx : SegFlags) (m : MptcpOption) (opt : Bytes) : Prop :=
  decode ctx opt = .ok m ∧ senderReservedZero ctx opt ∧ senderValueOk m

/-! ## Keys, tokens and IDSNs (§3.1) -/

/-- §3.1: with HMAC-SHA256 selected, the token MUST be the most significant
32 bits of SHA-256 of the key, the key hashed in network byte order. -/
def token (key : UInt64) : UInt32 := u32 ((sha256 (be64 key)).take 4)

/-- §3.1, §3.3.1: the IDSN MUST be the least significant (rightmost) 64 bits
of SHA-256 of the key. -/
def idsn (key : UInt64) : UInt64 := u64 ((sha256 (be64 key)).drop 24)

/-- §3.1: a key MUST be unique for the sending host across all its current
MPTCP connections. -/
def keyUniqueAcross (current : List UInt64) (key : UInt64) : Prop := key ∉ current

/-- §3.1, stateless server: if its token is not unique and it has no way to
generate another verifiable key, the connection MUST fall back to regular
TCP by not sending MP_CAPABLE in the SYN/ACK. -/
def statelessServerReply (localTokens : List UInt32) (key : UInt64) (canRegenerate : Bool)
    (reply : Option Capable) : Prop :=
  (token key ∈ localTokens ∧ canRegenerate = false) → reply = none

/-! ## MP_CAPABLE negotiation (§3.1) -/

def Capable.version : Capable → Nat
  | .synV1 v _ => v
  | .synAckV1 .. | .ackV1 .. | .ackDataV1 .. => 1
  | .synV0 .. | .synAckV0 .. | .ackV0 .. => 0

def Capable.checksumRequired : Capable → Bool
  | .synV1 _ f | .synAckV1 f _ | .ackV1 f _ _ | .ackDataV1 f _ _ _ _ => f.checksumRequired
  | .synV0 f _ | .synAckV0 f _ | .ackV0 f _ _ => f.checksumRequired

def Capable.crypto : Capable → Nat
  | .synV1 _ f | .synAckV1 f _ | .ackV1 f _ _ | .ackDataV1 f _ _ _ _ => f.crypto
  | .synV0 f _ | .synAckV0 f _ | .ackV0 f _ _ => f.crypto

/-- Key a SYN/ACK form declares (B's key). -/
def Capable.synAckKey? : Capable → Option UInt64
  | .synAckV1 _ k | .synAckV0 _ k => some k
  | _ => none

/-- Keys a third-packet form carries: (A's key, echoed B's key). -/
def Capable.ackKeys? : Capable → Option (UInt64 × UInt64)
  | .ackV1 _ a b | .ackDataV1 _ a b _ _ | .ackV0 _ a b => some (a, b)
  | _ => none

def exactlyOneBit (n : Nat) : Prop := n ≠ 0 ∧ n &&& (n - 1) = 0

/-- A host's MPTCP policy, the inputs the RFC leaves to the host. -/
structure HostPolicy where
  /-- Versions it supports. -/
  versions : List Nat
  /-- Crypto bits it supports, per version, as a bit mask in that version's
  layout. -/
  crypto : Nat → Nat
  /-- Whether it sets A in its own SYN or SYN/ACK. -/
  wantsChecksum : Bool
  /-- Whether it will use checksums when the peer requires them. If not, a
  received A = 1 makes it fall back (§3.1). -/
  acceptsChecksum : Bool

/-- §3.1: the replies a responder may send on the SYN/ACK, given the
MP_CAPABLE (if any) in the SYN.

* No MP_CAPABLE in the SYN: the SYN/ACK MUST NOT contain one.
* A SYN/ACK MP_CAPABLE signals a version ≤ the SYN's, has exactly one crypto
  bit set and, for the same version, that bit is one the initiator proposed
  and the responder supports.
* If the responder supports none of the proposals, it MUST respond without
  MP_CAPABLE.
* If A = 1 is received by a host that does not want checksums, it MUST fall
  back by ignoring the option: no MP_CAPABLE in the reply.
* Its own A bit is its own requirement (if either host requires checksums
  they are used).
* Omitting MP_CAPABLE (regular TCP) is always allowed. -/
def ResponderReply (p : HostPolicy) (syn : Option Capable) (reply : Option Capable) : Prop :=
  match syn, reply with
  | _, none => True
  | none, some _ => False
  | some s, some r =>
    r.synAckKey?.isSome ∧
    r.version ≤ s.version ∧ r.version ∈ p.versions ∧
    exactlyOneBit r.crypto ∧
    (r.version = s.version → r.crypto &&& s.crypto ≠ 0) ∧
    r.crypto &&& p.crypto r.version ≠ 0 ∧
    (s.checksumRequired = true → p.acceptsChecksum = true) ∧
    r.checksumRequired = p.wantsChecksum

/-- §3.1: checksums are used iff either host set A in its SYN or SYN/ACK. -/
def checksumsUsed (syn synAck : Capable) : Bool := syn.checksumRequired || synAck.checksumRequired

/-- §3.1: what the initiator may put on its third packet (the first ACK, or
the first ACK with data), given its SYN and the SYN/ACK.

* If the SYN/ACK has no MP_CAPABLE the session MUST operate as regular TCP:
  no MP_CAPABLE on the ACK.
* If A = 1 arrives at a host that does not want checksums it MUST fall back,
  ignoring the option as invalid.
* Otherwise the third packet MUST carry MP_CAPABLE ("it MUST include the
  MP_CAPABLE on the first ACK"), in the negotiated version's ACK form, with
  A's key, B's key echoed, and A equal to the checksum decision ("the
  initiator will set A=1 in the ACK"). Data parameters (Length 22/24) are used
  iff the packet carries the first data, and the checksum is present iff
  checksums are used (§3.3: missing or unexpected checksums are a protocol
  violation). -/
def InitiatorAck (p : HostPolicy) (keyA : UInt64) (syn : Capable) (synAck : Option Capable)
    (carriesData : Bool) (ack : Option Capable) : Prop :=
  match synAck with
  | none => ack = none
  | some sa =>
    if sa.checksumRequired = true ∧ p.acceptsChecksum = false then ack = none
    else
      ∃ a, ack = some a ∧
        a.version = sa.version ∧
        a.ackKeys? = (sa.synAckKey?.map fun kb => (keyA, kb)) ∧
        a.checksumRequired = checksumsUsed syn sa ∧
        (match a with
         | .ackV1 .. => carriesData = false
         | .ackDataV1 _ _ _ _ cs => carriesData = true ∧ (cs.isSome = checksumsUsed syn sa)
         | .ackV0 .. => True
         | _ => False)

/-- The outcome of the first-subflow handshake. -/
inductive HandshakeOutcome where
  | regularTcp
  | mptcp (version : Nat) (checksums : Bool) (keyA keyB : UInt64)
  deriving DecidableEq, Repr

/-- §3.1, §3.7: MPTCP is in use only if all three packets carry MP_CAPABLE;
if the SYN/ACK lacks it the session MUST be regular TCP; if the third packet
lacks it the session MUST fall back. The keys come from the SYN/ACK and the
ACK. -/
def handshakeOutcome (syn synAck ack : Option Capable) : HandshakeOutcome :=
  match syn, synAck, ack with
  | some s, some sa, some a =>
    match a.ackKeys?, sa.synAckKey? with
    | some (ka, kb), some kb' =>
      if kb = kb' ∧ a.version = sa.version then .mptcp a.version (checksumsUsed s sa) ka kb
      else .regularTcp
    | _, _ => .regularTcp
  | _, _, _ => .regularTcp

/-- §3.1 flag "C": if the peer set C in its MP_CAPABLE, this host MUST NOT try
to open additional subflows toward the peer's source address and port of the
first subflow. -/
def mayOpenSubflowTo (peerSetC : Bool) (towardFirstSubflowSource : Bool) : Prop :=
  peerSetC = true → towardFirstSubflowSource = false

/-- §3.1: the responder (B) checks that the echoed key is its own; a host that
thinks the negotiation is compromised MUST stop using MPTCP. -/
def responderAcceptsAck (keyB : UInt64) (ack : Capable) : Prop :=
  ∃ ka, ack.ackKeys? = some (ka, keyB)

/-- §3.1 (last paragraph) and §3.3.1: the SYN with MP_CAPABLE occupies the
first octet of data sequence space, so the first data octet of a host has
DSN = IDSN + 1; the SYN has relative subflow sequence number 0, so that octet
has SSN 1. The data parameters of an MP_CAPABLE ACK are "semantically
equivalent to those in a DSS option": this is the mapping they declare. -/
def capableDataMapping (keyA : UInt64) : Capable → Option Mapping
  | .ackDataV1 _ _ _ len cs =>
    some { dsn := .long (idsn keyA + 1), ssn := 1, dataLevelLength := len, checksum := cs }
  | _ => none

/-- §3.1: new subflows MUST NOT be established until a DSS option has been
received across the path. -/
def mayStartSubflows (dssReceivedOnPath : Bool) : Prop := dssReceivedOnPath = true

/-! ## MP_JOIN (§3.2) -/

/-- §3.2: HMAC with key (own key ++ peer key) over (own nonce ++ peer nonce).
HMAC-A = HMAC(Key-A + Key-B, R-A + R-B); HMAC-B = HMAC(Key-B + Key-A, R-B + R-A). -/
def joinHmac (ownKey peerKey : UInt64) (ownNonce peerNonce : UInt32) : Bytes :=
  hmacSha256 (be64 ownKey ++ be64 peerKey) (be32 ownNonce ++ be32 peerNonce)

/-- §3.2: the SYN/ACK carries the leftmost 64 bits of HMAC-B. -/
def joinSynAckHmac (keyB keyA : UInt64) (nonceB nonceA : UInt32) : UInt64 :=
  u64 ((joinHmac keyB keyA nonceB nonceA).take 8)

/-- §3.2: the ACK carries the leftmost 160 bits (20 octets) of HMAC-A. -/
def joinAckHmac (keyA keyB : UInt64) (nonceA nonceB : UInt32) : Bytes :=
  (joinHmac keyA keyB nonceA nonceB).take 20

/-- Connection state an MP_JOIN exchange is checked against. -/
structure JoinKeys where
  /-- The initiator of the new subflow (A). -/
  keyA : UInt64
  /-- The responder (B). -/
  keyB : UInt64

/-- §3.2: the MP_JOIN SYN that A sends carries Token-B (the token the receiver
uses for the connection). -/
def joinSynOk (k : JoinKeys) : MptcpOption → Prop
  | .joinSyn _ _ tok _ => tok = token k.keyB
  | _ => False

/-- §3.2: B's SYN/ACK carries the truncated HMAC-B over R-B, R-A. -/
def joinSynAckOk (k : JoinKeys) (nonceA : UInt32) : MptcpOption → Prop
  | .joinSynAck _ _ h nB => h = joinSynAckHmac k.keyB k.keyA nB nonceA
  | _ => False

/-- §3.2: A's ACK carries the truncated HMAC-A over R-A, R-B. -/
def joinAckOk (k : JoinKeys) (nonceA nonceB : UInt32) : MptcpOption → Prop
  | .joinAck h => h = joinAckHmac k.keyA k.keyB nonceA nonceB
  | _ => False

/-- A RST that may carry an MP_TCPRST whose reason is in `reasons` (§3.6:
the option is optional on any RST). -/
def RstWith (reasons : List TcpRstReason) (opts : List MptcpOption) : Prop :=
  ∀ o ∈ opts, ∃ t r, o = .tcpRst t r ∧ r ∈ reasons

/-- A reply segment: a RST with options, or a non-RST segment with options. -/
inductive Reply where
  | rst (opts : List MptcpOption)
  | segment (flags : SegFlags) (opts : List MptcpOption)
  deriving Repr

/-- §3.2, §3.8: B's reply to a SYN carrying MP_JOIN.

* Unknown token, or local policy refuses: B MUST reply with a RST; an
  MP_TCPRST, if included, carries "MPTCP-specific error" or "Administratively
  prohibited".
* Known token: B SHOULD reply with a SYN/ACK carrying MP_JOIN with its nonce
  and the truncated HMAC-B; refusing with a RST stays allowed by local policy. -/
def ResponderJoinReply (knownTokens : List UInt32) (keysFor : UInt32 → Option JoinKeys)
    (syn : MptcpOption) (reply : Reply) : Prop :=
  match syn with
  | .joinSyn _ _ tok nA =>
    let refuse := match reply with
      | .rst opts => RstWith [.mptcpSpecific, .adminProhibited] opts
      | .segment .. => False
    if tok ∈ knownTokens then
      refuse ∨
      (match reply, keysFor tok with
       | .segment f opts, some k =>
         f.syn = true ∧ f.ack = true ∧ ∃ o ∈ opts, joinSynAckOk k nA o
       | _, _ => False)
    else refuse
  | _ => True

/-- §3.2, §3.8: A's reaction to the SYN/ACK of its MP_JOIN SYN. If the SYN/ACK
has no MP_JOIN, or its HMAC is not the expected one, A MUST close the subflow
with a RST (with an MP_TCPRST "MPTCP-specific error" if any). Otherwise A
sends the ACK with the 160-bit HMAC-A and no data (sending it places the
subflow in PRE_ESTABLISHED, where sending data is not permissible). -/
def InitiatorJoinAck (k : JoinKeys) (nonceA : UInt32) (synAckOpts : List MptcpOption)
    (reply : Reply) (replyPayload : Bytes) : Prop :=
  match synAckOpts.find? (fun o => match o with | .joinSynAck .. => true | _ => false) with
  | some (.joinSynAck _ _ h nB) =>
    if joinSynAckHmac k.keyB k.keyA nB nonceA = h then
      match reply with
      | .segment f opts =>
        f.syn = false ∧ f.ack = true ∧ replyPayload = [] ∧ ∃ x ∈ opts, joinAckOk k nonceA nB x
      | .rst _ => False
    else
      match reply with
      | .rst opts => RstWith [.mptcpSpecific] opts
      | .segment .. => False
  | _ =>
    match reply with
    | .rst opts => RstWith [.mptcpSpecific] opts
    | .segment .. => False

/-- §3.2, §3.8: B's reaction to the third packet. If the MP_JOIN is missing
from the ACK or the HMAC is not the expected one, B MUST close the subflow
with a RST. Otherwise receipt MUST trigger a regular TCP ACK. -/
def ResponderJoinFinal (k : JoinKeys) (nonceA nonceB : UInt32) (ackOpts : List MptcpOption)
    (reply : Reply) : Prop :=
  ((∃ o ∈ ackOpts, joinAckOk k nonceA nonceB o) →
    match reply with
    | .segment f _ => f.ack = true ∧ f.syn = false ∧ f.rst = false
    | .rst _ => False) ∧
  ((¬∃ o ∈ ackOpts, joinAckOk k nonceA nonceB o) →
    match reply with
    | .rst opts => RstWith [.mptcpSpecific] opts
    | .segment .. => False)

/-! ## DSS (§3.3) -/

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

/-- Ones'-complement sum of 16-bit big-endian words, an odd final octet padded
with zero (RFC 793 checksum arithmetic). The result is < 2^16. -/
def onesSum (bs : Bytes) : Nat :=
  let rec go : Bytes → Nat → Nat
    | [], acc => acc
    | [b], acc => let s := acc + b.toNat * 256; s % 65536 + s / 65536
    | b0 :: b1 :: t, acc =>
      let s := acc + b0.toNat * 256 + b1.toNat
      go t (s % 65536 + s / 65536)
  go bs 0

/-- §3.3.1 Figure 10: the pseudo-header, the DSN always as 64 bits. -/
def pseudoHeader (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) : Bytes :=
  be64 dsn64 ++ be32 ssn ++ be16 dll ++ [0, 0]

/-- §3.3.1: the DSS checksum is the standard TCP checksum (ones' complement of
the ones'-complement sum) over the pseudo-header and the data the mapping
covers. -/
def dssChecksum (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) (data : Bytes) : UInt16 :=
  UInt16.ofNat (65535 - onesSum (pseudoHeader dsn64 ssn dll ++ data))

/-- A receiver's checksum test: the ones'-complement sum over pseudo-header,
data and checksum is all ones. (This accepts both ones'-complement zeros.) -/
def dssChecksumValid (dsn64 : UInt64) (ssn : UInt32) (dll : UInt16) (data : Bytes)
    (cs : UInt16) : Prop :=
  onesSum (pseudoHeader dsn64 ssn dll ++ data ++ be16 cs) = 65535

/-- §3.3: a checksum present without having been negotiated, or absent when
negotiated: the receiver MUST close the subflow with a RST (an MP_TCPRST, if
any, "MPTCP-specific error"). Applies equally to MP_CAPABLE data parameters,
which are semantically equivalent (§3.1). Returns whether the mapping is
consistent with the negotiation. -/
def checksumPresenceOk (negotiated : Bool) (m : Mapping) : Bool :=
  m.checksum.isSome == negotiated

def ReplyToChecksumPresence (negotiated : Bool) (m : Mapping) (reply : Option Reply) : Prop :=
  checksumPresenceOk negotiated m = false →
    ∃ opts, reply = some (.rst opts) ∧ RstWith [.mptcpSpecific] opts

/-- The segment a DSS (or MP_CAPABLE with data) arrives on or is sent on. -/
structure SegmentView where
  flags : SegFlags
  /-- Relative subflow sequence number of the first payload octet (the SYN of
  the subflow is 0), modulo 2^32. -/
  relSeq : Nat
  payload : Bytes

/-- §3.3.1 sender rules for one DSS mapping on one segment, with `dsn64` the
mapping's full 64-bit data sequence number and `coveredData` the subflow data
the mapping covers (`subflowLength` octets, possibly spread over several
segments).

* The mapping MUST apply to some or all of the subflow sequence space in the
  segment that carries it (when the segment carries data and the mapping is
  not infinite).
* An infinite mapping has Data-Level Length 0 and checksum 0.
* A DATA_FIN not attached to data has SSN 0 and Data-Level Length 1, and its
  checksum covers only the pseudo-header (§3.3.3).
* Otherwise, when checksums are in use, the checksum is the TCP checksum over
  the pseudo-header and the covered data.
* The checksum is present iff checksums were negotiated (§3.3). -/
def MappingSenderOk (negotiated : Bool) (seg : SegmentView) (dataFin : Bool) (m : Mapping)
    (dsn64 : UInt64) (coveredData : Bytes) : Prop :=
  checksumPresenceOk negotiated m = true ∧
  (m.dsn.low32 = dsn64.toNat % 2 ^ 32) ∧
  (m.dsn.wide = true → m.dsn = .long dsn64) ∧
  (if m.dataLevelLength = 0 then
     m.checksum = none ∨ m.checksum = some 0
   else
     coveredData.length = subflowLength m dataFin ∧
     (dataFin = true ∧ seg.payload = [] → m.ssn = 0 ∧ m.dataLevelLength = 1) ∧
     (seg.payload ≠ [] →
       ∃ i, i < seg.payload.length ∧
         (seg.relSeq + i + 2 ^ 32 - m.ssn.toNat) % 2 ^ 32 < subflowLength m dataFin) ∧
     (∀ cs, m.checksum = some cs → cs = dssChecksum dsn64 m.ssn m.dataLevelLength coveredData))

/-- §3.3.3: DATA_FIN occupies the last octet of the mapping, so its DSN is
DSN + Data-Level Length − 1, and it is acknowledged by a Data ACK of
DSN + Data-Level Length (example: DSN 80, length 11 → DATA_FIN at 90, Data ACK
91). The DATA_FIN position is defined only through a mapping, so F is sent
with M. -/
def dataFinDsn (dsn64 : UInt64) (m : Mapping) : UInt64 :=
  dsn64 + UInt64.ofNat m.dataLevelLength.toNat - 1

def dataFinAck (dsn64 : UInt64) (m : Mapping) : UInt64 :=
  dsn64 + UInt64.ofNat m.dataLevelLength.toNat

def dssSenderFinOk (d : Dss) : Prop := d.dataFin = true → d.mapping.isSome

/-- §3.3.1: a receiver MUST accept a 32-bit DSN and promote it to 64 bits by
incrementing the upper 32 bits each time the lower 32 bits wrap, with a
sanity check that the wrap happens at the expected time (a jump from a high
to a low value) and not because of an out-of-order packet. The allowed
promotions of `low` against the reference 64-bit value `ref`: same upper
half; the next upper half only if the low half fell (a wrap); the previous
upper half only if the low half rose (an out-of-order segment from before a
wrap). Which of these an implementation picks is its sanity check. -/
def PromoteDsn (ref : UInt64) (low : UInt32) (v : UInt64) : Prop :=
  let hi := ref.toNat / 2 ^ 32
  let rl := ref.toNat % 2 ^ 32
  v.toNat % 2 ^ 32 = low.toNat ∧
  (v.toNat / 2 ^ 32 = hi ∨
   (v.toNat / 2 ^ 32 = hi + 1 ∧ low.toNat < rl) ∨
   (hi ≥ 1 ∧ v.toNat / 2 ^ 32 = hi - 1 ∧ low.toNat > rl))

/-- §3.3.2: data received with a 64-bit DSN MUST be acknowledged with a
64-bit Data ACK; after a 32-bit DSN either width is allowed. -/
def DataAckWidthOk (lastReceivedDsnWide : Bool) (dataAck : SeqField) : Prop :=
  lastReceivedDsnWide = true → dataAck.wide = true

/-- §3.3.1: an implementation MUST send the full 64-bit DSN if it transmits at
a rate where the 32-bit value could wrap within the MSL (applies to the
mapping DSN and the Data ACK). -/
def WideWhenWrapRisk (wrapRisk : Bool) (d : Dss) : Prop :=
  wrapRisk = true →
    (∀ a, d.dataAck = some a → a.wide = true) ∧ (∀ m, d.mapping = some m → m.dsn.wide = true)

/-- §3.7: until a segment it sent has been acknowledged with a DSS carrying a
Data ACK, a sender MUST include a DSS with a Data Sequence Mapping in every
segment (that carries data). -/
def MappingRequiredUntilDataAck (dataAckSeen : Bool) (seg : SegmentView)
    (opts : List MptcpOption) : Prop :=
  dataAckSeen = false → seg.payload ≠ [] →
    ∃ d, MptcpOption.dss d ∈ opts ∧ d.mapping.isSome

/-! ## ADD_ADDR and REMOVE_ADDR (§3.4) -/

/-- §3.4.1: the ADD_ADDR HMAC is the rightmost 64 bits of HMAC-SHA256 with key
(sender's key ++ receiver's key) over Address ID, address and port; with no
port, the message still has 2 zero octets. -/
def addAddrHmac (senderKey receiverKey : UInt64) (addrId : UInt8) (addr : IpAddr)
    (port : Option UInt16) : UInt64 :=
  let msg := [addrId] ++ addr.bytes ++ (match port with | some p => be16 p | none => [0, 0])
  u64 ((hmacSha256 (be64 senderKey ++ be64 receiverKey) msg).drop 24)

/-- §3.4.1: a fresh ADD_ADDR (E = 0) carries the correct truncated HMAC. -/
def addAddrSenderOk (senderKey receiverKey : UInt64) (a : AddAddr) : Prop :=
  a.echo = false → a.truncHmac = some (addAddrHmac senderKey receiverKey a.addrId a.addr a.port)

/-- §3.4.1: a receiver of a fresh ADD_ADDR echoes the same option back with
E = 1 and no HMAC. -/
def addAddrEcho (a : AddAddr) : AddAddr := { a with echo := true, truncHmac := none }

/-- §3.4.1: what a receiver does with a fresh ADD_ADDR. If it cannot validate
the HMAC it SHOULD silently ignore the option. A host MAY discard
advertisements at will. If it accepts it, it sends the echo. -/
inductive AddAddrAction where
  | ignore
  | acceptAndEcho (echo : AddAddr)
  deriving Repr

def AddAddrReceive (senderKey receiverKey : UInt64) (a : AddAddr) (act : AddAddrAction) : Prop :=
  match act with
  | .ignore => True
  | .acceptAndEcho e =>
    a.echo = false ∧ e = addAddrEcho a ∧
    a.truncHmac = some (addAddrHmac senderKey receiverKey a.addrId a.addr a.port)

/-- §3.4.1: Address IDs MUST uniquely identify an address for the sender
within the connection: an ADD_ADDR with an already-assigned ID MUST carry the
same address (the port may differ); replacing an ID MUST first remove it.
`assigned` is the sender's current ID-to-address map. Address ID 0 is the
implicit ID of the first subflow's addresses (§3.2). -/
def addAddrIdOk (assigned : List (UInt8 × IpAddr)) (a : AddAddr) : Prop :=
  ∀ ad, (a.addrId, ad) ∈ assigned → ad = a.addr

/-- §3.4.2, §3.8: a REMOVE_ADDR for an unknown Address ID is silently ignored.
The IDs it removes are those listed that are known. -/
def removedIds (known : List UInt8) : MptcpOption → List UInt8
  | .removeAddr ids => ids.filter (· ∈ known)
  | _ => []

/-! ## MP_PRIO (§3.3.8) -/

/-- §3.3.8: MP_PRIO sets the backup flag of the subflow it is sent on, as a
request from the data receiver to the data sender for one direction. -/
def prioApply (current : Bool) : MptcpOption → Bool
  | .prio b => b
  | _ => current

/-! ## MP_FASTCLOSE (§3.5) -/

/-- §3.5: MP_FASTCLOSE carries the key of the receiving host as declared in
the initial handshake, on an ACK (option A) or a RST (option R). -/
def fastCloseSenderOk (peerKey : UInt64) (seg : SegFlags) : MptcpOption → Prop
  | .fastClose k => k = peerKey ∧ (seg.ack = true ∨ seg.rst = true)
  | _ => True

/-- §3.5: a receiver accepts MP_FASTCLOSE only with its own key. On an ACK it
answers on the same subflow with a RST and resets all subflows; on a RST it
resets all subflows. Either way it closes the connection. -/
def fastCloseValid (ownKey : UInt64) : MptcpOption → Prop
  | .fastClose k => k = ownKey
  | _ => False

/-! ## MP_TCPRST (§3.6) -/

/-- §3.6: MP_TCPRST is carried on a TCP RST. U, V, W MUST be 0 on send
(`senderReservedZero`) and are ignored on receipt (`decode`). -/
def tcpRstSenderOk (seg : SegFlags) : MptcpOption → Prop
  | .tcpRst .. => seg.rst = true
  | _ => True

/-! ## MP_FAIL and fallback (§3.7) -/

/-- §3.7: MP_FAIL is sent on a RST (multiple subflows, or non-contiguous data)
or on the subflow-level ACK (single subflow, contiguous data). Its DSN is the
DSN at the start of the mapping whose checksum failed. -/
def failSenderOk (seg : SegFlags) (failedMappingDsn : UInt64) : MptcpOption → Prop
  | .fail d => d = failedMappingDsn ∧ (seg.rst = true ∨ seg.ack = true)
  | _ => True

/-- §3.7: the allowed reactions of a receiver to a DSS checksum failure on a
mapping starting at `dsn`.

* With several subflows, or non-contiguous data in flight: close the subflow
  with a RST that includes MP_FAIL(dsn).
* With a single subflow and contiguous data: send MP_FAIL(dsn) on the
  subflow-level ACK. -/
def ChecksumFailureReply (singleSubflowContiguous : Bool) (dsn : UInt64) (reply : Reply) : Prop :=
  match reply with
  | .rst opts => MptcpOption.fail dsn ∈ opts
  | .segment f opts => singleSubflowContiguous = true ∧ f.ack = true ∧ f.rst = false ∧
      MptcpOption.fail dsn ∈ opts

/-- §3.7: the receiver of an MP_FAIL MUST discard all data following the DSN
it names and MUST NOT DATA_ACK it; a receiver of an MP_FAIL on a non-RST
segment MUST also respond with an MP_FAIL in the reverse direction and revert
to regular TCP. The highest Data ACK it may send afterwards is the failed DSN. -/
def dataAckAfterFail (failDsn : UInt64) (ack : UInt64) : Prop := ack.toNat ≤ failDsn.toNat

def MustAnswerFail (received : Reply) (answer : List MptcpOption) : Prop :=
  match received with
  | .segment _ opts => (∃ d, MptcpOption.fail d ∈ opts) → ∃ d, MptcpOption.fail d ∈ answer
  | .rst _ => True

/-- §3.7: falling back on the first subflow, the sender sends one final DSS
mapping with Data-Level Length 0 (infinite mapping) and then no MPTCP
options. Once fallen back, MPTCP MUST NOT be resumed. -/
def isInfiniteMapping : MptcpOption → Prop
  | .dss d => ∃ m, d.mapping = some m ∧ m.dataLevelLength = 0
  | _ => False

/-- §3.7: segments sent after fallback (the list after the infinite-mapping
segment) carry no MPTCP option. -/
def NoOptionsAfterFallback (after : List (List MptcpOption)) : Prop :=
  ∀ opts ∈ after, opts = []

/-- §3.7: an ACK for data (not just the SYN) arriving without a DSS Data ACK
means the path is not MPTCP capable. On an MP_JOIN subflow the host MUST close
it with a RST (an MP_TCPRST, if any, "Middlebox interference"); on the first
subflow with no other subflows it MUST fall back to regular TCP, sending an
infinite mapping. -/
inductive NoDataAckReaction where
  | resetSubflow (opts : List MptcpOption)
  | fallBack (finalDss : MptcpOption)
  deriving Repr

def ReactToAckWithoutDataAck (isJoinSubflow : Bool) (r : NoDataAckReaction) : Prop :=
  match r with
  | .resetSubflow opts => isJoinSubflow = true ∧ RstWith [.middleboxInterference] opts
  | .fallBack d => isJoinSubflow = false ∧ isInfiniteMapping d

/-! ## Error table (§3.8) -/

/-- §3.8: the required reactions it lists.

* Unknown token in MP_JOIN, HMAC failure in the MP_JOIN ACK, or missing
  MP_JOIN in the SYN/ACK: send RST.
* DSN out of window: drop the data, send no Data ACK for it.
* Remove request for an unknown Address ID: silently ignore. -/
inductive ErrorCase where
  | joinUnknownToken
  | joinHmacFailure
  | joinMissingInSynAck
  | dsnOutOfWindow
  | removeUnknownAddrId
  deriving DecidableEq, Repr

inductive Reaction where
  | sendRst
  | dropNoDataAck
  | ignore
  deriving DecidableEq, Repr

def requiredReaction : ErrorCase → Reaction
  | .joinUnknownToken | .joinHmacFailure | .joinMissingInSynAck => .sendRst
  | .dsnOutOfWindow => .dropNoDataAck
  | .removeUnknownAddrId => .ignore

/-- What a receiver does with a rejected MP_CAPABLE: §3.1 says an option with
B = 1 not understood, or with no crypto bit, MUST be ignored, the handshake
then being a regular TCP handshake. The RFC states no reaction for the other
rejections. -/
def capableErrorIgnored : DecodeError → Prop
  | .capableExtensibility | .capableNoCrypto => True
  | _ => False

end MptcpSpec
