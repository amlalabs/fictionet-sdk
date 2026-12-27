import SerialArithmetic
import TcpWireSpec.RfcQuotes1

/-!
# TCP segment format and options: the wire spec

The wire format of TCP segments and options (RFC 9293 §§3.1–3.2, RFC 7323
§§2.2–2.3 and §3.2, RFC 2018 §§2–3):

* fixed header decoding (`parseHeader`, `Flags.ofNat`, `headerLen`,
  `optionArea`, `payload`), IP length limits (`maxSegmentLen`), and the
  ones' complement pseudo-header checksum (`computedChecksum`, `checksumOk`);
* option framing and decoding (`parseOptions`, `OptionsTolerated`,
  `decodeOption`, `lengthRule`, `wrongLength`, `sackBlocks`, `maxShift`);
* segment reception and encoding (`decode`, `HasError`, `Received`,
  `Encodes`, `OptionChoice`).

A codec decides these rules from the segment octets and pseudo-header alone;
`crates/protocols/tcp` proves its code meets them (`TcpSegmentRfc`, `TcpOptionRfc`).
Host state-machine, connection-log, configuration and clock rules live in
`TcpProtoSpec` (which imports this module) and are proved by `crates/layers/tcp`.
-/

namespace TcpProtoSpec

/-! ## Bytes and numbers -/

abbrev Bytes := List UInt8

/-- Octet `i` of `bs` as a number, or 0 past the end. -/
def byteAt (bs : Bytes) (i : Nat) : Nat := (bs.getD i 0).toNat

/-- Big-endian 16-bit value at offset `i` (network byte order, RFC 9293 §3.1). -/
def be16At (bs : Bytes) (i : Nat) : Nat := byteAt bs i * 256 + byteAt bs (i + 1)

/-- Big-endian 32-bit value at offset `i`. -/
def be32At (bs : Bytes) (i : Nat) : Nat := be16At bs i * 65536 + be16At bs (i + 2)

/-- `n` written big-endian in `w` octets (`n` taken modulo `256^w`). -/
def beBytes (w n : Nat) : Bytes :=
  (List.range w).map fun i => UInt8.ofNat (n / 256 ^ (w - 1 - i))

/-- Modular "less than" on 32-bit numbers, RFC 7323 §5.2: `s < t` if
`0 < (t - s) < 2^31`. RFC 9293 §3.4 compares sequence numbers the same way.
This is the shared RFC 1982 §3.2 classification at the TCP width; antipodal
values, half a cycle apart, are neither less nor greater here
(`TcpProtoSpec.SerialEquivalence.lt32_eq`: the earlier unsigned 32-bit
formula). -/
def lt32 (s t : UInt32) : Bool :=
  decide (SerialArithmetic.classify SerialArithmetic.tcpBits s.toNat t.toNat = some .less)

/-- `s ≤ t` in the same modular order. -/
def le32 (s t : UInt32) : Bool := s == t || lt32 s t

/-- `lo ≤ x < lo + n` in sequence space (RFC 9293 §3.4, modular): the shared
forward distance from `lo` to `x` is below `n`. A length of a whole cycle or
more holds every value; for lengths up to one cycle this is the shared
`inWindow` (`TcpProtoSpec.SerialEquivalence.inRange32_inWindow`). -/
def inRange32 (lo : UInt32) (n : Nat) (x : UInt32) : Bool :=
  (SerialArithmetic.distance SerialArithmetic.tcpBits lo.toNat x.toNat).any (· < n)

/-! ## Control bits (RFC 9293 §3.1) -/


/-- The eight control bits, in header order from the most significant bit of
octet 13: CWR, ECE, URG, ACK, PSH, RST, SYN, FIN. -/
structure Flags where
  cwr : Bool
  ece : Bool
  urg : Bool
  ack : Bool
  psh : Bool
  rst : Bool
  syn : Bool
  fin : Bool
deriving DecidableEq, Repr

/-- Read the control bits from octet 13 (bit 7 is CWR, bit 0 is FIN). -/
def Flags.ofNat (b : Nat) : Flags :=
  { cwr := b.testBit 7, ece := b.testBit 6, urg := b.testBit 5, ack := b.testBit 4,
    psh := b.testBit 3, rst := b.testBit 2, syn := b.testBit 1, fin := b.testBit 0 }

/-! ## The header (RFC 9293 §3.1, Figure 1) -/


/-- Every field of the fixed header, as decoded. `reserved` is kept as
received: the receiver ignores it (§3.1 "must be ignored in received
segments"), and a sender must send zero (see `Encodes`). -/
structure Header where
  srcPort : UInt16
  dstPort : UInt16
  seq : UInt32
  ack : UInt32
  /-- Data Offset: number of 32-bit words in the header, 0..15. -/
  dataOffset : Nat
  /-- The 4 reserved bits, 0..15. -/
  reserved : Nat
  flags : Flags
  /-- Unsigned (MUST-1). -/
  window : UInt16
  checksum : UInt16
  urgent : UInt16
deriving DecidableEq, Repr

/-- The fixed header is 20 octets (five 32-bit words). -/
def fixedHeaderLen : Nat := 20

/-- Decode the fixed 20-octet header. Meaningful only when `bs` has at least
20 octets. -/
def parseHeader (bs : Bytes) : Header :=
  { srcPort := UInt16.ofNat (be16At bs 0)
    dstPort := UInt16.ofNat (be16At bs 2)
    seq := UInt32.ofNat (be32At bs 4)
    ack := UInt32.ofNat (be32At bs 8)
    dataOffset := byteAt bs 12 / 16
    reserved := byteAt bs 12 % 16
    flags := Flags.ofNat (byteAt bs 13)
    window := UInt16.ofNat (be16At bs 14)
    checksum := UInt16.ofNat (be16At bs 16)
    urgent := UInt16.ofNat (be16At bs 18) }


/-- Header length in octets given by the Data Offset (§3.1: words of 32 bits). -/
def headerLen (bs : Bytes) : Nat := 4 * (byteAt bs 12 / 16)


/-- The option area: octets 20 up to the header length. §3.1:
`size(Options) == (DOffset-5)*32`, padding after EOL included. -/
def optionArea (bs : Bytes) : Bytes := (bs.drop fixedHeaderLen).take (headerLen bs - fixedHeaderLen)

/-- The data: everything after the header (§3.1 "Data: variable length"). -/
def payload (bs : Bytes) : Bytes := bs.drop (headerLen bs)

/-! ## The IP layer and the checksum (RFC 9293 §3.1, "Checksum") -/

/-- The IP layer under the segment, with the addresses the pseudo-header
uses. -/
inductive Network where
  | ipv4 (src dst : BitVec 32)
  | ipv6 (src dst : BitVec 128)
deriving DecidableEq, Repr


/-- The largest IP payload carrying a TCP segment without IPv6 jumbograms
(RFC 8200 §3 / RFC 791 §3.1: 16-bit Payload Length = 65535). -/
def maxIpPayload : Nat := 65535

/-- The largest segment the IP layer can carry. IPv4: Total Length is 16 bits
and counts the IP header, which is at least 20 octets (RFC 791 §3.1), so a
segment has at most 65515 octets; this also keeps the 16-bit TCP Length of
the pseudo-header exact. IPv6 without jumbograms: Payload Length is 16 bits
and counts any extension headers (RFC 8200 §3), so at most 65535. -/
def maxSegmentLen : Network → Nat
  | .ipv4 _ _ => 65535 - 20
  | .ipv6 _ _ => 65535


/-- 16-bit words of `bs`; an odd final octet is padded on its right with zero
for checksum purposes only. -/
def words16 : Bytes → List Nat
  | [] => []
  | [a] => [a.toNat * 256]
  | a :: b :: r => (a.toNat * 256 + b.toNat) :: words16 r

/-- Ones' complement addition of two 16-bit values (end-around carry). -/
def onesAdd (a b : Nat) : Nat :=
  let s := a + b
  if s < 65536 then s else s - 65535

/-- Ones' complement sum of 16-bit words. -/
def onesSum (ws : List Nat) : Nat := ws.foldl onesAdd 0

/-- 16-bit ones' complement of a value. -/
def onesComplement (x : Nat) : Nat := 65535 - x

/-- Two 16-bit values that are the same number in ones' complement:
equal, or the two representations of zero (0x0000 and 0xFFFF). -/
def onesEq (a b : Nat) : Bool := a == b || (a == 0 && b == 65535) || (a == 65535 && b == 0)

/-- The protocol number of TCP (IANA), the PTCL of the IPv4 pseudo-header and
the Next Header of the IPv6 pseudo-header. -/
def protocolTcp : UInt8 := 6


/-- The pseudo-header for a segment of `tcpLen` octets (`tcpLen` at most
`maxSegmentLen`, which `decode` checks first).
IPv4 (§3.1, Figure 2): source, destination, zero, PTCL, 16-bit TCP Length.
IPv6 (§3.1, RFC 8200 §8.1): source, destination, 32-bit Upper-Layer Packet
Length, three zero octets, Next Header. -/
def pseudoHeader : Network → Nat → Bytes
  | .ipv4 s d, len => beBytes 4 s.toNat ++ beBytes 4 d.toNat ++ [0, protocolTcp] ++ beBytes 2 len
  | .ipv6 s d, len => beBytes 16 s.toNat ++ beBytes 16 d.toNat ++ beBytes 4 len ++ [0, 0, 0, protocolTcp]

/-- The segment with its checksum field (octets 16 and 17) replaced by zeros,
as §3.1 requires while computing the checksum. -/
def zeroChecksumField (bs : Bytes) : Bytes := (bs.set 16 0).set 17 0


/-- The checksum a segment must carry: the 16-bit ones' complement of the
ones' complement sum of all 16-bit words of the pseudo-header, header and
data, with the checksum field taken as zero (§3.1). -/
def computedChecksum (net : Network) (bs : Bytes) : Nat :=
  onesComplement (onesSum (words16 (pseudoHeader net bs.length ++ zeroChecksumField bs)))


/-- The checksum field holds the computed checksum as a ones' complement
number (MUST-2, MUST-3). -/
def checksumOk (net : Network) (bs : Bytes) : Bool :=
  onesEq (parseHeader bs).checksum.toNat (computedChecksum net bs)

/-! ## Options (RFC 9293 §3.1 "Options", §3.2; RFC 7323 §2.2, §3.2; RFC 2018 §2, §3) -/

/-- Option kinds this spec gives a meaning to. -/
def kindEol : UInt8 := 0
def kindNop : UInt8 := 1
def kindMss : UInt8 := 2
def kindWindowScale : UInt8 := 3
def kindSackPermitted : UInt8 := 4
def kindSack : UInt8 := 5
def kindTimestamps : UInt8 := 8


/-- A SACK block: Left Edge, the first sequence number of the block, and
Right Edge, the sequence number just after its last octet (RFC 2018 §3). -/
structure SackBlock where
  left : UInt32
  right : UInt32
deriving DecidableEq, Repr






/-- A decoded option. EOL and NOP are layout and carry no meaning, so they do
not appear in the decoded list. -/
inductive TcpOption where
  /-- Kind 2, length 4: the maximum receive segment size of the sender
  (RFC 9293 §3.2). -/
  | mss (value : UInt16)
  /-- Kind 3, length 3: shift.cnt (RFC 7323 §2.2). Any value 0..255 decodes;
  a value above 14 is used as 14 (RFC 7323 §2.3, see `effectiveShift`). -/
  | windowScale (shiftCnt : UInt8)
  /-- Kind 4, length 2 (RFC 2018 §2). -/
  | sackPermitted
  /-- Kind 5, length 8n+2 with n ≥ 1: n blocks in order (RFC 2018 §3). -/
  | sack (blocks : List SackBlock)
  /-- Kind 8, length 10: TSval and TSecr (RFC 7323 §3.2). -/
  | timestamps (tsVal tsEcr : UInt32)
  /-- Any other kind, which must have a length field (MUST-68). The receiver
  ignores it without error (MUST-6). `data` is the option-data octets. -/
  | unknown (kind : UInt8) (data : Bytes)
deriving DecidableEq, Repr



/-- The option-length rule of the kinds with a defined format: MSS is 4
(RFC 9293 §3.2), Window Scale is 3 (RFC 7323 §2.2), SACK-Permitted is 2
(RFC 2018 §2), Timestamps is 10 (RFC 7323 §3.2), and SACK is 8n+2 for
n ≥ 1 blocks (RFC 2018 §3: "A SACK option that specifies n blocks will have
a length of 8*n+2 bytes"; an option with no block reports nothing). Other
kinds have no rule beyond the framing. -/
def lengthRule (k : UInt8) : Option (Nat → Bool) :=
  if k = kindMss then some (· == 4)
  else if k = kindWindowScale then some (· == 3)
  else if k = kindSackPermitted then some (· == 2)
  else if k = kindTimestamps then some (· == 10)
  else if k = kindSack then some fun l => 10 ≤ l && (l - 2) % 8 == 0
  else none

/-- A framed option of kind `k` whose option-length `len` breaks its kind's
rule. -/
def wrongLength (k : UInt8) (len : Nat) : Bool :=
  match lengthRule k with
  | some ok => !ok len
  | none => false

/-- The SACK blocks of a SACK option's data, 8 octets each, left edge first
(RFC 2018 §3, network byte order). -/
def sackBlocks : Bytes → List SackBlock
  | a0 :: a1 :: a2 :: a3 :: b0 :: b1 :: b2 :: b3 :: rest =>
    { left := UInt32.ofNat (be32At [a0, a1, a2, a3] 0),
      right := UInt32.ofNat (be32At [b0, b1, b2, b3] 0) } :: sackBlocks rest
  | _ => []


/-- The meaning of one framed option whose option-data is `data` (the
option-length already checked against `lengthRule`). -/
def decodeOption (k : UInt8) (data : Bytes) : TcpOption :=
  if k = kindMss then .mss (UInt16.ofNat (be16At data 0))
  else if k = kindWindowScale then .windowScale (data.getD 0 0)
  else if k = kindSackPermitted then .sackPermitted
  else if k = kindSack then .sack (sackBlocks data)
  else if k = kindTimestamps then .timestamps (UInt32.ofNat (be32At data 0)) (UInt32.ofNat (be32At data 4))
  else .unknown k data

/-- Why a segment is not a valid message. -/
inductive DecodeError where
  /-- Fewer than the 20 octets of the fixed header (§3.1). -/
  | tooShort
  /-- More octets than the IP layer can carry (`maxSegmentLen`). -/
  | tooLong
  /-- Data Offset below 5: the header cannot be shorter than the fixed part
  (§3.1, `size(Options) == (DOffset-5)*32`). -/
  | dataOffsetTooSmall
  /-- Data Offset points past the end of the segment (§3.1: it says where the
  data begins). -/
  | dataOffsetBeyondSegment
  /-- The checksum field does not match the computed checksum (MUST-3). -/
  | badChecksum
  /-- An option of kind `kind` with an illegal option-length (MUST-7): no
  length octet, a length below 2, a length running past the option area, or
  a length its kind's format does not allow. -/
  | illegalOptionLength (kind : UInt8)
  /-- An octet after End of Option List that is not zero (MUST-69). -/
  | nonZeroPadding
deriving DecidableEq, Repr




/-- Strict decoding of the option area: exactly the byte strings §3.1 and §3.2
allow, with the first error in option order.

* Kind 0 (EOL) ends the list; the rest of the area must be zeros (MUST-69).
* Kind 1 (NOP) is one octet; options need not be word aligned (MUST-64).
* Every other kind has a length octet counting kind, length and data
  (§3.1 case 2, MUST-68); it must be at least 2 and fit in the area, and it
  must meet its kind's `lengthRule`.
* The end of the area also ends the list (EOL is needed only if the options
  stop before the header ends, §3.2). -/
def parseOptions : Bytes → Except DecodeError (List TcpOption)
  | [] => .ok []
  | [k] =>
    if k = kindEol then .ok []
    else if k = kindNop then .ok []
    else .error (.illegalOptionLength k)
  | k :: l :: body =>
    if k = kindEol then
      if (l :: body).all (· == 0) then .ok [] else .error .nonZeroPadding
    else if k = kindNop then parseOptions (l :: body)
    else
      let len := l.toNat
      if len < 2 ∨ body.length < len - 2 then .error (.illegalOptionLength k)
      else if wrongLength k len then .error (.illegalOptionLength k)
      else
        match parseOptions (body.drop (len - 2)) with
        | .ok os => .ok (decodeOption k (body.take (len - 2)) :: os)
        | .error e => .error e
termination_by bs => bs.length
decreasing_by
  all_goals simp_wf
  all_goals omega


/-- Option lists a receiver may take from an option area, including the
latitude the RFC leaves it (RFC 9293 §3.1: implementations "MUST be prepared
to handle an illegal option length", with reset as a suggested procedure,
MUST-7; MUST-69 binds the sender's padding but gives the receiver no rule).
On a strictly valid area this relation has exactly the strict result.

* `eol`: EOL ends the list; the padding after it may be left unchecked.
* `skipWrongLength`: a framed option of a known kind with a length its
  format does not allow may be passed over like an unknown option.
* `stopIllegal`: at a length that cannot be framed (none, below 2, past the
  end), the receiver may stop reading options. -/
inductive OptionsTolerated : Bytes → List TcpOption → Prop where
  | nil : OptionsTolerated [] []
  | eol (rest : Bytes) : OptionsTolerated (kindEol :: rest) []
  | nop {rest os} : OptionsTolerated rest os → OptionsTolerated (kindNop :: rest) os
  | option {k l body os} :
      k ≠ kindEol → k ≠ kindNop → 2 ≤ l.toNat → l.toNat - 2 ≤ body.length →
      wrongLength k l.toNat = false →
      OptionsTolerated (body.drop (l.toNat - 2)) os →
      OptionsTolerated (k :: l :: body) (decodeOption k (body.take (l.toNat - 2)) :: os)
  | skipWrongLength {k l body os} :
      k ≠ kindEol → k ≠ kindNop → 2 ≤ l.toNat → l.toNat - 2 ≤ body.length →
      wrongLength k l.toNat = true →
      OptionsTolerated (body.drop (l.toNat - 2)) os →
      OptionsTolerated (k :: l :: body) os
  | stopIllegal {k rest} :
      k ≠ kindEol → k ≠ kindNop →
      (match rest with
       | [] => True
       | l :: body => l.toNat < 2 ∨ body.length < l.toNat - 2) →
      OptionsTolerated (k :: rest) []

/-! ## The segment -/

/-- A decoded segment: every header field, the options in order, the data. -/
structure Segment where
  header : Header
  options : List TcpOption
  data : Bytes
deriving DecidableEq, Repr

/-- Strict decoding: exactly the byte strings that are valid TCP segments
under `net` (§3.1, §3.2), checked in this order: length, data offset,
checksum (MUST-3; the field equals the computed checksum as a ones'
complement number), options. -/
def decode (net : Network) (bs : Bytes) : Except DecodeError Segment :=
  if bs.length < fixedHeaderLen then .error .tooShort
  else if maxSegmentLen net < bs.length then .error .tooLong
  else
    let h := parseHeader bs
    if h.dataOffset < 5 then .error .dataOffsetTooSmall
    else if bs.length < 4 * h.dataOffset then .error .dataOffsetBeyondSegment
    else if !checksumOk net bs then .error .badChecksum
    else
      match parseOptions (optionArea bs) with
      | .error e => .error e
      | .ok os => .ok { header := h, options := os, data := payload bs }

/-- Every error a segment has. The RFC fixes no order of checks, so a
receiver may report any one of them. Option errors need a sound header and a
checksum that passes (MUST-3: a segment that fails the checksum carries no
information to act on), and are the first error of the strict option
parse. -/
def HasError (net : Network) (bs : Bytes) : DecodeError → Prop
  | .tooShort => bs.length < fixedHeaderLen
  | .tooLong => maxSegmentLen net < bs.length
  | .dataOffsetTooSmall => fixedHeaderLen ≤ bs.length ∧ (parseHeader bs).dataOffset < 5
  | .dataOffsetBeyondSegment =>
      fixedHeaderLen ≤ bs.length ∧ bs.length < 4 * (parseHeader bs).dataOffset
  | .badChecksum => fixedHeaderLen ≤ bs.length ∧ checksumOk net bs = false
  | e =>
      fixedHeaderLen ≤ bs.length ∧ bs.length ≤ maxSegmentLen net ∧
      5 ≤ (parseHeader bs).dataOffset ∧ 4 * (parseHeader bs).dataOffset ≤ bs.length ∧
      checksumOk net bs = true ∧ parseOptions (optionArea bs) = .error e

/-- What a receiver does with the octets of one arriving segment. -/
inductive RxOutcome where
  | accept (seg : Segment)
  | drop (e : DecodeError)
  /-- Reset the connection: the procedure §3.1 suggests for an illegal option
  length (MUST-7). -/
  | reset (e : DecodeError)
deriving DecidableEq, Repr



/-- The outcomes allowed for octets `bs` arriving over `net`.

* Accept only with a sound header and a checksum that passes (MUST-3), with
  every header field as decoded (reserved bits kept but ignored, §3.1), the
  data after the header, and an option list the receiver may take.
* Drop only for an error the segment has.
* Reset only for an illegal option length (MUST-7) in a segment whose
  checksum passes, so a corrupted segment can never reset a connection.

A segment with no error cannot be dropped or reset here, and is accepted
with exactly its strict decoding. -/
def Received (net : Network) (bs : Bytes) : RxOutcome → Prop
  | .accept seg =>
      fixedHeaderLen ≤ bs.length ∧ bs.length ≤ maxSegmentLen net ∧
      5 ≤ (parseHeader bs).dataOffset ∧ 4 * (parseHeader bs).dataOffset ≤ bs.length ∧
      checksumOk net bs = true ∧
      seg.header = parseHeader bs ∧ seg.data = payload bs ∧
      OptionsTolerated (optionArea bs) seg.options
  | .drop e => HasError net bs e
  | .reset e => (∃ k, e = .illegalOptionLength k) ∧ HasError net bs e




/-- Octets `bs` are a correctly generated segment `seg` over `net`: they
decode strictly to `seg` (so the length fits the IP layer and the padding
after EOL is zero, MUST-69), the reserved bits are zero ("Must be zero
in generated segments", RFC 9293 §3.1), and the checksum field holds the computed checksum
as a 16-bit ones' complement number (§3.1, RFC 1071, RFC 1624, MUST-2: both
0x0000 and 0xFFFF represent ones' complement zero). Option order and NOP
placement are free: they do not change the decoded list. -/
def Encodes (net : Network) (seg : Segment) (bs : Bytes) : Prop :=
  decode net bs = .ok seg ∧ seg.header.reserved = 0 ∧
  onesEq (parseHeader bs).checksum.toNat (computedChecksum net bs) = true

/-! ## What a segment means (RFC 9293 §3.1, §3.4, §3.8.5) -/

/-- The acknowledgment number is significant only when ACK is set (§3.1). -/
def Segment.ackNumber? (s : Segment) : Option UInt32 :=
  if s.header.flags.ack then some s.header.ack else none


/-- The urgent pointer is interpreted only when URG is set; it is the urgent
field added to the segment sequence number, and points to the octet after
the urgent data (§3.1, §3.8.5, MUST-62). -/
def Segment.urgentPointer? (s : Segment) : Option UInt32 :=
  if s.header.flags.urg then some (s.header.seq + UInt32.ofNat s.header.urgent.toNat) else none

/-- Sequence number of the first data octet: the sequence number, or ISN+1
when SYN is set (§3.1 "Sequence Number"). -/
def Segment.firstDataSeq (s : Segment) : UInt32 :=
  if s.header.flags.syn then s.header.seq + 1 else s.header.seq


/-- SEG.LEN: octets of data plus one for SYN and one for FIN (§3.4). -/
def Segment.segLen (s : Segment) : Nat :=
  s.data.length + (if s.header.flags.syn then 1 else 0) + (if s.header.flags.fin then 1 else 0)

/-- SYN segments: a <SYN> or <SYN,ACK> (RFC 7323 §2.2). -/
def Segment.isSyn (s : Segment) : Bool := s.header.flags.syn

/-- An initial <SYN>: SYN set and ACK clear (RFC 7323 §2.2, §3.2). -/
def Segment.isInitialSyn (s : Segment) : Bool := s.header.flags.syn && !s.header.flags.ack

/-- A <SYN,ACK>. -/
def Segment.isSynAck (s : Segment) : Bool := s.header.flags.syn && s.header.flags.ack

/-- MSS values carried by a segment. -/
def Segment.mssValues (s : Segment) : List Nat :=
  s.options.filterMap fun | .mss v => some v.toNat | _ => none

/-- Window Scale shift counts carried by a segment. -/
def Segment.wsValues (s : Segment) : List Nat :=
  s.options.filterMap fun | .windowScale c => some c.toNat | _ => none

/-- Timestamps options (TSval, TSecr) carried by a segment. -/
def Segment.tsValues (s : Segment) : List (UInt32 × UInt32) :=
  s.options.filterMap fun | .timestamps v e => some (v, e) | _ => none

/-- The segment carries SACK-Permitted. -/
def Segment.hasSackPermitted (s : Segment) : Bool := s.options.contains .sackPermitted

/-- The block lists of the SACK options a segment carries. -/
def Segment.sackValues (s : Segment) : List (List SackBlock) :=
  s.options.filterMap fun | .sack bs => some bs | _ => none

/-- A value read from options that may appear more than once. The RFCs give
no rule for duplicates, so a receiver may use any one of them; with none
present the option is absent. -/
def OptionChoice {α : Type} (vs : List α) (chosen : Option α) : Prop :=
  match chosen with
  | none => vs = []
  | some v => v ∈ vs


/-- The largest shift count (RFC 7323 §2.2, §2.3). -/
def maxShift : Nat := 14

end TcpProtoSpec
