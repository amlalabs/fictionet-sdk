/-!
# TCP segment format and options, specified from the RFCs

Written from the RFC text alone (RFC 9293, RFC 7323, RFC 2018), independent
of any implementation, so it can judge one.

## Scope

* RFC 9293 §3.1: the TCP header, every field, the checksum over the IPv4 and
  IPv6 pseudo-headers, the control bits, the data offset and the option area.
  The segment length is bounded by the IP length fields (RFC 791 §3.1,
  RFC 8200 §3).
* RFC 9293 §3.2: the option framing (kind, length, data), End of Option List,
  No-Operation and Maximum Segment Size, with the rules for receiving unknown
  options (MUST-5, MUST-6, MUST-68) and illegal lengths (MUST-7), word
  alignment (MUST-64), padding after EOL (MUST-69), and MSS placement (MUST-65).
* RFC 9293 §3.7.1: what the MSS option means and the effective send MSS
  every sent segment must fit (MUST-14, MUST-15, MUST-16, MUST-67), since §3.2
  points there for the option's meaning.
* RFC 9293 §3.1 / §3.4 / §3.8.5: what the sequence number, acknowledgment
  number, window and urgent pointer of a decoded segment mean (MUST-1,
  MUST-62), and when a sender must set URG.
* RFC 9293 §3.10.7.4 (Table 6): the segment acceptability test, which
  RFC 7323 §2.4 rule 1 and PAWS rule R2 are stated over.
* RFC 7323 §2: the Window Scale option, its format, where it may be sent,
  negotiation, the shift limit of 14, how the window field is scaled, and the
  window retraction rules of §2.4 (rules 1, 3, 4 and 5).
* RFC 7323 §3, §4, §5: the Timestamps option, its format, where it may and
  must be sent, the TSecr echo rule, TS.Recent initialization from the
  handshake (§5.2, Appendix D), the TS.Recent update rule, PAWS (R1-R5), RST
  handling, the 24-day invalidation (§5.5), and the timestamp clock
  requirements (§4.1, §5.4).
* RFC 2018 §2-§4: SACK-Permitted and SACK, their formats, where they may be
  sent, and the MUST rules on the blocks a data receiver reports.

## Left out, with the reason

* The rest of the connection state machine, retransmission timing,
  congestion control and the user interface (RFC 9293 §3.3-§3.10 apart from
  the acceptability test): they have no wire format of their own. The rules
  here take what they need from that machine as inputs (RCV.NXT, the windows,
  SND.UP, the retransmission count).
* RFC 2018 §5 and §8, how a data sender uses SACK blocks to choose
  retransmissions: retransmission strategy, with no rule on what is sent or
  accepted on the wire beyond what RFC 9293 already says.
* RFC 7323 §2.4 rule 2 and the SHOULD rules of RFC 2018 §4 (as many blocks as
  possible, repeating recent blocks) and RFC 7323 §4.3 (A) and (B) (which
  TSval to echo with delayed ACKs or holes): SHOULD-level choices. The
  sender's TSecr is stated as an echo of TS.Recent, which §4.3 rules 1-3 fix.
* D-SACK (RFC 2883): an optional extension a receiver may use; a stack that
  never sends D-SACK conforms, and D-SACK blocks received decode as SACK
  blocks, since the format is the same.
* TCP Fast Open (RFC 7413), MPTCP (RFC 8684), TCP-AO (RFC 5925), experimental
  options (RFC 6994): opt-in extensions that stock clients and servers do not
  send by default. Here they are options with a length field that the
  receiver ignores (MUST-6), and they decode as `TcpOption.unknown` with
  their bytes kept.
* ECN (RFC 3168), which gives CWR and ECE their meaning: opt-in, and the bits
  are decoded here as fields.
* IPv6 jumbograms (RFC 2675): opt-in at the IP layer; without them the IPv6
  Payload Length field bounds the segment to 65535 octets.
* Path MTU discovery, which RFC 7323 §5.7 requires of a PAWS
  implementation: an IP-layer mechanism with no TCP wire format. MMS_S is an
  input.
* RFC 7323 Appendix A (option layout) is a recommendation, not a rule, so
  option order and NOP placement are free here.
-/

namespace TcpSpec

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
`0 < (t - s) < 2^31`, computed in unsigned 32-bit arithmetic. RFC 9293 §3.4
compares sequence numbers the same way. -/
def lt32 (s t : UInt32) : Bool := 0 < (t - s).toNat && (t - s).toNat < 2 ^ 31

/-- `s ≤ t` in the same modular order. -/
def le32 (s t : UInt32) : Bool := s == t || lt32 s t

/-- `lo ≤ x < lo + n` in sequence space (RFC 9293 §3.4, modular). -/
def inRange32 (lo : UInt32) (n : Nat) (x : UInt32) : Bool := (x - lo).toNat < n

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
  all_goals (try simp only [List.length_drop])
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
decode strictly to `seg` (so the length fits the IP layer, the checksum is
the computed one, MUST-2, and the padding after EOL is zero, MUST-69), and
the reserved bits are zero (§3.1 "Must be zero in generated segments").
Option order and NOP placement are free: they do not change the decoded
list. -/
def Encodes (net : Network) (seg : Segment) (bs : Bytes) : Prop :=
  decode net bs = .ok seg ∧ seg.header.reserved = 0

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

/-! ## Segment acceptability (RFC 9293 §3.10.7.4, Table 6) -/

/-- The four cases of Table 6, for a receiver with RCV.NXT = `rcvNxt` and
RCV.WND = `rcvWnd` octets. -/
def acceptable (rcvNxt : UInt32) (rcvWnd : Nat) (s : Segment) : Bool :=
  let len := s.segLen
  if len = 0 then
    if rcvWnd = 0 then s.header.seq == rcvNxt else inRange32 rcvNxt rcvWnd s.header.seq
  else if rcvWnd = 0 then false
  else
    inRange32 rcvNxt rcvWnd s.header.seq ||
    inRange32 rcvNxt rcvWnd (s.header.seq + UInt32.ofNat len - 1)

/-- The receive window a receiver tests against, and every window it has
announced on this connection. -/
structure RcvWindow where
  rcvNxt : UInt32
  /-- RCV.WND in octets. -/
  rcvWnd : Nat
  /-- (ACK field, window in octets) of every <ACK> this side has sent. -/
  sentAcks : List (UInt32 × Nat)

/-- The "in window" verdict a receiver may give a segment.

* RFC 7323 §2.4 rule 1: "The receiver MUST honor, as in window, any segment
  that would have been in window for any <ACK> sent by the receiver", so a
  segment that passes Table 6 for the current window or for any window it
  announced is in window.
* Otherwise it is not, except that with RCV.WND = 0 §3.10.7.4 lets the
  receiver make "special allowance ... to accept valid ACKs, URGs, and
  RSTs". -/
def InWindowOk (rw : RcvWindow) (s : Segment) (inWindow : Bool) : Prop :=
  let passes := acceptable rw.rcvNxt rw.rcvWnd s = true ∨
    ∃ p ∈ rw.sentAcks, acceptable p.1 p.2 s = true
  (passes → inWindow = true) ∧ (inWindow = true → passes ∨ rw.rcvWnd = 0)

/-! ## Maximum Segment Size (RFC 9293 §3.2, §3.7.1) -/

inductive IpVersion where
  | v4
  | v6
deriving DecidableEq, Repr

def Network.version : Network → IpVersion
  | .ipv4 _ _ => .v4
  | .ipv6 _ _ => .v6

/-- Default send MSS when the peer sent no MSS option at connection setup:
536 for IPv4, 1220 for IPv6 (MUST-15). -/
def defaultSendMss : IpVersion → Nat
  | .v4 => 536
  | .v6 => 1220

/-- SendMSS from the peer's SYN segment (MUST-14, MUST-15). An MSS option in a
segment without SYN is not part of setup. -/
def SendMss (v : IpVersion) (peerSyn : Segment) (m : Nat) : Prop :=
  peerSyn.isSyn = true ∧
  match peerSyn.mssValues with
  | [] => m = defaultSendMss v
  | vs => m ∈ vs

/-- Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize
(MUST-16). -/
def effSndMss (sendMss mmsS tcpHdrSize ipOptionSize : Nat) : Nat :=
  min (sendMss + 20) mmsS - tcpHdrSize - ipOptionSize

/-- A segment's data fits the effective send MSS (MUST-16). TCPhdrsize is the
segment's own header, fixed part and options (§3.7.1: "for each segment sent,
the sender should adjust the data length accordingly"). -/
def SegmentSizeOk (sendMss mmsS ipOptionSize : Nat) (s : Segment) : Prop :=
  s.data.length ≤ effSndMss sendMss mmsS (4 * s.header.dataOffset) ipOptionSize

/-! ## Window Scale (RFC 7323 §2) -/

/-- The largest shift count (RFC 7323 §2.2, §2.3). -/
def maxShift : Nat := 14

/-- A received shift.cnt above 14 MUST be used as 14 (RFC 7323 §2.3). -/
def effectiveShift (shiftCnt : Nat) : Nat := min shiftCnt maxShift

/-- Snd.Wind.Shift and Rcv.Wind.Shift. -/
structure WindowShifts where
  snd : Nat
  rcv : Nat
deriving DecidableEq, Repr

/-- The shifts after the handshake (RFC 7323 §2.2, §2.3). Scaling is enabled
only if both SYN segments carried Window Scale. `ourWs` is the R this side
sent in its SYN, if it sent one. A Window Scale option in a segment without
SYN is ignored. Then Snd.Wind.Shift = S (at most 14) and Rcv.Wind.Shift = R;
otherwise both are zero. -/
def WindowShiftsAgreed (ourWs : Option Nat) (peerSyn : Segment) (sh : WindowShifts) : Prop :=
  match ourWs with
  | some r =>
      (peerSyn.isSyn = true ∧ ∃ s ∈ peerSyn.wsValues, sh.snd = effectiveShift s ∧ sh.rcv = r) ∨
      ((peerSyn.isSyn = false ∨ peerSyn.wsValues = []) ∧ sh.snd = 0 ∧ sh.rcv = 0)
  | none => sh.snd = 0 ∧ sh.rcv = 0

/-- The send window a received segment offers: the window field unscaled in
a SYN segment, otherwise shifted left by Snd.Wind.Shift (RFC 7323 §2.2,
§2.3); always unsigned (MUST-1). -/
def peerWindow (s : Segment) (sndShift : Nat) : Nat :=
  if s.isSyn then s.header.window.toNat else s.header.window.toNat * 2 ^ sndShift

/-! ## Timestamps (RFC 7323 §3, §4, §5) -/

/-- TSecr is valid only if ACK is set; otherwise the receiver MUST ignore it
(RFC 7323 §3.2). -/
def tsEcrMeaningful (s : Segment) : Bool := s.header.flags.ack

/-- Snd.TS.OK: TSopt was negotiated, that is both the <SYN> and the
<SYN,ACK> carried it (RFC 7323 §3.2). -/
def tsNegotiated (syn synAck : Segment) : Bool :=
  syn.isInitialSyn && !syn.tsValues.isEmpty && synAck.isSynAck && !synAck.tsValues.isEmpty

/-- The receiver's timestamp state (RFC 7323 §4.3, §5.5). -/
structure TsState where
  tsRecent : UInt32
  /-- False after invalidation (§5.5). -/
  tsRecentValid : Bool
  lastAckSent : UInt32
deriving DecidableEq, Repr

/-- The timestamp state with the times the 24-day rule needs (ms). -/
structure TsConn where
  st : TsState
  /-- When the last segment was sent or received. -/
  lastSegmentMs : Nat
  /-- When TS.Recent was last recorded. -/
  lastRecordMs : Nat
deriving DecidableEq, Repr

/-- 24 days in milliseconds (RFC 7323 §5.5). -/
def tsIdleLimitMs : Nat := 24 * 24 * 60 * 60 * 1000

/-- The TSval PAWS uses for a segment: one of its Timestamps options
(`OptionChoice`) when TSopt was negotiated, and none otherwise, since a TSopt
on a connection that did not negotiate it MUST be ignored (RFC 7323 §3.2). -/
def PawsTsInput (negotiated : Bool) (s : Segment) (tsVal : Option UInt32) : Prop :=
  if negotiated then OptionChoice (s.tsValues.map (·.1)) tsVal else tsVal = none

/-- TS.Recent at the end of the handshake (RFC 7323 §5.2: "TSval timestamps
sent on <SYN> and <SYN,ACK> segments are used to initialize PAWS"; Appendix D:
on the peer's <SYN> or <SYN,ACK> "save SEG.TSval in the variable TS.Recent",
and "Last.ACK.sent is set to RCV.NXT", which is SEG.SEQ+1). `peerSyn` is the
SYN segment received from the peer and `t` the time it arrived. -/
def TsInit (peerSyn : Segment) (t : Nat) (c : TsConn) : Prop :=
  peerSyn.isSyn = true ∧
  ∃ v ∈ peerSyn.tsValues.map (·.1),
    c = { st := { tsRecent := v, tsRecentValid := true, lastAckSent := peerSyn.header.seq + 1 },
          lastSegmentMs := t, lastRecordMs := t }

/-- What PAWS decides for an arriving segment (RFC 7323 §5.3). -/
inductive PawsVerdict where
  /-- R1: not acceptable; send an ACK and drop the segment. -/
  | rejectSendAck
  /-- R2: outside the window; normal TCP rejection. -/
  | outsideWindow
  /-- R4/R5: accept, in sequence or queued out of sequence. -/
  | accept
deriving DecidableEq, Repr

/-- R3 applies: the segment's TSval is recorded in TS.Recent. -/
def pawsRecords (st : TsState) (s : Segment) (tsVal : Option UInt32) (inWindow : Bool) : Bool :=
  !s.header.flags.rst &&
  match tsVal with
  | none => false
  | some v => !(st.tsRecentValid && lt32 v st.tsRecent) && inWindow && le32 s.header.seq st.lastAckSent

/-- Basic PAWS on a synchronized connection, run once when the segment first
arrives (RFC 7323 §5.3), before the regular acceptability check.
`tsVal` is the TSval chosen by `PawsTsInput`, `inWindow` the acceptability
result (`InWindowOk`).

* An <RST> is never PAWS-checked and its Timestamps option never updates
  state (RFC 7323 §5.2).
* R1: TSval < TS.Recent with TS.Recent valid → reject and send an ACK.
* R2: outside the window → reject.
* R3: if TSval ≥ TS.Recent (or TS.Recent invalid, §5.5) and
  SEG.SEQ ≤ Last.ACK.sent, record TSval in TS.Recent (§4.3 rule 2). -/
def paws (st : TsState) (s : Segment) (tsVal : Option UInt32) (inWindow : Bool) :
    PawsVerdict × TsState :=
  if s.header.flags.rst then (if inWindow then .accept else .outsideWindow, st)
  else
    match tsVal with
    | none => (if inWindow then .accept else .outsideWindow, st)
    | some v =>
      if st.tsRecentValid && lt32 v st.tsRecent then (.rejectSendAck, st)
      else if !inWindow then (.outsideWindow, st)
      else if le32 s.header.seq st.lastAckSent then
        (.accept, { st with tsRecent := v, tsRecentValid := true })
      else (.accept, st)

/-- One arriving segment on a connection that negotiated TSopt, at time `t`.
`invalidate` is the implementation's choice to invalidate TS.Recent first
(RFC 7323 §5.5), bounded on both sides:

* it MUST happen when the connection has been idle (no segment sent or
  received) for more than 24 days ("require that an implementation of PAWS
  include a mechanism to 'invalidate' the TS.Recent value when a connection
  is idle for more than 24 days");
* it may happen only when TS.Recent has not been recorded for more than 24
  days (§5.5 leaves the idle clock to the implementation, with "update a
  clock ... whenever TS.Recent is updated" as its example; invalidation is
  sanctioned only for an outdated TS.Recent).

PAWS then runs on the possibly invalidated state. -/
def TsArrive (c : TsConn) (t : Nat) (s : Segment) (tsVal : Option UInt32) (inWindow : Bool)
    (invalidate : Bool) (verdict : PawsVerdict) (c' : TsConn) : Prop :=
  c.lastSegmentMs ≤ t ∧ PawsTsInput true s tsVal ∧
  (tsIdleLimitMs < t - c.lastSegmentMs → invalidate = true) ∧
  (invalidate = true → tsIdleLimitMs < t - c.lastRecordMs) ∧
  let st1 := if invalidate then { c.st with tsRecentValid := false } else c.st
  verdict = (paws st1 s tsVal inWindow).1 ∧
  c' = { st := (paws st1 s tsVal inWindow).2,
         lastSegmentMs := t,
         lastRecordMs := if pawsRecords st1 s tsVal inWindow then t else c.lastRecordMs }

/-- One sent segment at time `t`: Last.ACK.sent holds "the ACK field from the
last segment sent" (RFC 7323 §4.3 rule 1). -/
def TsSend (c : TsConn) (t : Nat) (s : Segment) (c' : TsConn) : Prop :=
  c.lastSegmentMs ≤ t ∧
  c' = { c with st := if s.header.flags.ack then { c.st with lastAckSent := s.header.ack } else c.st,
                lastSegmentMs := t }

/-- The timestamp states a connection can be in: initialized from the peer's
SYN segment, then changed only by arriving and sent segments. TS.Recent is
never set or invalidated any other way. -/
inductive TsReachable (peerSyn : Segment) : TsConn → Prop where
  | init {t c} : TsInit peerSyn t c → TsReachable peerSyn c
  | arrive {c c' t s tsVal inWindow invalidate verdict} :
      TsReachable peerSyn c → TsArrive c t s tsVal inWindow invalidate verdict c' →
      TsReachable peerSyn c'
  | send {c c' t s} : TsReachable peerSyn c → TsSend c t s c' → TsReachable peerSyn c'

/-- The full check of one arriving segment: the window verdict meets
`InWindowOk` (RFC 7323 §2.4 rule 1) and the timestamp state moves by
`TsArrive`. -/
def PawsCheck (rw : RcvWindow) (c : TsConn) (t : Nat) (s : Segment) (tsVal : Option UInt32)
    (inWindow invalidate : Bool) (verdict : PawsVerdict) (c' : TsConn) : Prop :=
  InWindowOk rw s inWindow ∧ TsArrive c t s tsVal inWindow invalidate verdict c'

/-- Reactions to a non-<RST> segment that lacks the Timestamps option on a
connection that negotiated it (RFC 7323 §3.2): the receiver SHOULD drop it
silently and MUST NOT abort the connection. -/
inductive MissingTsReaction where
  | dropSilently
  | process
  | abort
deriving DecidableEq, Repr

def MissingTsReactionOk : MissingTsReaction → Prop
  | .abort => False
  | _ => True

/-- RTTM rule (RFC 7323 §4.1): a received TSecr MAY update the RTT estimate
only if the segment advances SND.UNA, and only when ACK is set (§3.2). -/
def MayUseTsEcrForRtt (s : Segment) (advancesSndUna : Bool) : Prop :=
  tsEcrMeaningful s = true ∧ advancesSndUna = true

/-- The sender's timestamp clock (RFC 7323 §5.4): `ticks t` is the number of
ticks at time `t` (ms), and TSval at time `t` is `offset + ticks t` modulo
2^32 (a per-connection offset is allowed, §5.4). -/
structure TsClock where
  ticks : Nat → Nat
  offset : Nat

def TsClock.value (c : TsClock) (t : Nat) : UInt32 := UInt32.ofNat (c.offset + c.ticks t)

/-- RFC 7323 §4.1: "Values of this clock MUST be at least approximately
proportional to real time". The RFC does not quantify "approximately", so the
tolerance is a parameter: there is a rate of `num / den` ticks per ms such
that, over every interval, the ticks counted differ from the rate times the
elapsed time by at most one tick plus `tolPpm` parts per million of the
ideal count. -/
def TsClockProportional (c : TsClock) (tolPpm : Nat) : Prop :=
  ∃ num den : Nat, 0 < num ∧ 0 < den ∧
    ∀ t₁ t₂, t₁ ≤ t₂ →
      let dTicks := c.ticks t₂ - c.ticks t₁
      let dt := t₂ - t₁
      dTicks * den * 1000000 ≤ dt * num * 1000000 + den * 1000000 + tolPpm * dt * num ∧
      dt * num * 1000000 ≤ dTicks * den * 1000000 + den * 1000000 + tolPpm * dt * num

/-- RFC 7323 §4.1 and §5.4: the clock is approximately proportional to real
time (within `tolPpm`); monotonic non-decreasing; it MUST tick at least once
for each 2^31 bytes sent (`bytesSent t` counts bytes sent by time `t`); and
its recycling time MUST be greater than MSL (fewer than 2^32 ticks in any
interval of `mslMs`). -/
def TsClockOk (c : TsClock) (tolPpm : Nat) (bytesSent : Nat → Nat) (mslMs : Nat) : Prop :=
  TsClockProportional c tolPpm ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → c.ticks t₁ ≤ c.ticks t₂) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → 2 ^ 31 ≤ bytesSent t₂ - bytesSent t₁ → c.ticks t₁ < c.ticks t₂) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → t₂ - t₁ ≤ mslMs → c.ticks t₂ - c.ticks t₁ < 2 ^ 32)

/-- TSvals sent on one connection never go back in the modular order
(RFC 7323 §5.2, §5.4): each sent non-<RST> TSval is not less than the one
before it. -/
def TsValsMonotonic : List UInt32 → Prop
  | a :: b :: rest => lt32 b a = false ∧ TsValsMonotonic (b :: rest)
  | _ => True

/-! ## SACK (RFC 2018 §3, §4) -/

/-- The segment that triggered an ACK: its first data sequence number, its
data length, and whether it advanced the Acknowledgment Number. -/
structure AckTrigger where
  firstSeq : UInt32
  len : Nat
  advancedAck : Bool
deriving DecidableEq, Repr

/-- What the data receiver holds when it builds a SACK option: `held x` is
true when octet `x` has been received and queued above RCV.NXT. -/
structure SackState where
  held : UInt32 → Bool
  trigger : Option AckTrigger

/-- One reported block (RFC 2018 §3): it is non-empty, lies above the
Acknowledgment Number ("non-contiguous blocks of data that have been received
and queued"), every octet in it is held, and it is "contiguous and isolated":
the octets at Left Edge - 1 and at Right Edge have not been received. -/
def SackBlockOk (st : SackState) (ack : UInt32) (b : SackBlock) : Prop :=
  lt32 b.left b.right = true ∧ lt32 ack b.left = true ∧
  (∀ x : UInt32, inRange32 b.left (b.right - b.left).toNat x = true → st.held x = true) ∧
  st.held (b.left - 1) = false ∧ st.held b.right = false

/-- The blocks of one SACK option (RFC 2018 §4): every block is a held,
isolated block, and the first one "MUST specify the contiguous block of data
containing the segment which triggered this ACK, unless that segment advanced
the Acknowledgment Number field in the header". Blocks after the first may be
in any order. -/
def SackOptionOk (st : SackState) (ack : UInt32) : List SackBlock → Prop
  | [] => False
  | first :: rest =>
      SackBlockOk st ack first ∧ (∀ b ∈ rest, SackBlockOk st ack b) ∧
      match st.trigger with
      | some tr =>
          tr.advancedAck = false → 0 < tr.len →
          (tr.firstSeq - first.left).toNat + tr.len ≤ (first.right - first.left).toNat
      | none => True

/-! ## Sending rules -/

/-- What the sender knows when it builds a segment. -/
structure SendContext where
  /-- MMS_R: the largest transport message it can receive (§3.7.1). -/
  mmsR : Nat
  /-- MMS_S: the largest transport message it may send (§3.7.1). -/
  mmsS : Nat
  /-- SendMSS (§3.7.1), fixed by `SendContextOk`. -/
  sendMss : Nat
  /-- IPoptionsize: the IPv4 options or IPv6 extension headers sent with the
  segment (§3.7.1). -/
  ipOptionSize : Nat
  /-- R: the shift it would like for its receive window (RFC 7323 §2.3). -/
  rcvShiftWanted : Nat
  /-- Rcv.Wind.Shift in force (R when scaling was negotiated, else 0). -/
  rcvWindShift : Nat
  /-- RCV.WND, the receive window it offers, in octets. -/
  rcvWnd : Nat
  /-- The SYN segment received from the peer, if any: the peer's initial
  <SYN> on the passive side or with crossing SYNs, the <SYN,ACK> on the
  active side. -/
  peerSyn : Option Segment
  /-- This side's initial <SYN> carried Timestamps. -/
  ourSynHadTs : Bool
  /-- The SYNs crossed (simultaneous open), RFC 7323 §3.2. -/
  crossingSyns : Bool
  /-- Snd.TS.OK (RFC 7323 §3.2). -/
  sndTsOk : Bool
  /-- The timestamp state: none until a TSval has been received in the
  peer's SYN segment (`SendContextOk`). -/
  ts : Option TsConn
  /-- The current value of this side's timestamp clock (RFC 7323 §3.2). -/
  tsClockNow : UInt32
  /-- For an <RST> sent in reply to a segment: that segment's TSval
  (RFC 7323 §5.2). -/
  replyToTsVal : Option UInt32
  /-- The connection is established (§3.1 "Acknowledgment Number"). -/
  established : Bool
  /-- SND.UP, if urgent data has been sent by the user (§3.8.5, §3.10.2). -/
  sndUp : Option UInt32
  /-- SEG.ACK and the window in octets (SEG.WND << Snd.Wind.Shift) of the
  most recent <ACK> received, if any (RFC 7323 §2.4). -/
  peerAckWindow : Option (UInt32 × Nat)
  /-- How many times this segment's data has been sent before: 0 for the
  initial transmission (RFC 7323 §2.4 rules 3-5). -/
  retransmission : Nat
  /-- The data receiver's queue, for SACK options (RFC 2018 §4). -/
  sack : SackState

/-- The context agrees with the connection's history.

* SendMSS comes from the peer's SYN (MUST-14, MUST-15); before one has
  arrived, the default (MUST-15).
* The timestamp state, once there is one, is reachable from the peer's SYN
  segment (RFC 7323 §5.2, §4.3, §5.5); there is one whenever that SYN carried
  a TSval (Appendix D: "if one is found, save SEG.TSval in the variable
  TS.Recent"). -/
def SendContextOk (net : Network) (ctx : SendContext) : Prop :=
  (match ctx.peerSyn with
   | some ps => SendMss net.version ps ctx.sendMss
   | none => ctx.sendMss = defaultSendMss net.version) ∧
  (match ctx.ts with
   | some c => ∃ ps, ctx.peerSyn = some ps ∧ TsReachable ps c
   | none => ∀ ps, ctx.peerSyn = some ps → ps.tsValues = [])

/-- The peer's initial <SYN> carried an option: `ctx.peerSyn` is an initial
<SYN> and `p` holds for it. -/
def SendContext.peerInitialSyn (ctx : SendContext) (p : Segment → Bool) : Bool :=
  match ctx.peerSyn with
  | some ps => ps.isInitialSyn && p ps
  | none => false

/-- The rules a generated segment must meet beyond its encoding.

* MSS only in SYN segments (MUST-65), value at most MMS_R - 20 (MUST-67).
* Window Scale only in a SYN; in a <SYN,ACK> only if the peer's initial
  <SYN> carried one; shift.cnt = R and R ≤ 14 (RFC 7323 §2.2, §2.3).
* Window field: in a SYN segment not scaled (RFC 7323 §2.2), so the offered
  window capped at the largest value the 16-bit field holds; otherwise
  RCV.WND >> Rcv.Wind.Shift (RFC 7323 §2.3), which must fit the field.
* Timestamps in a <SYN,ACK> only if the peer's initial <SYN> carried one, or
  the SYNs crossed and one of them carried one (RFC 7323 §3.2).
* Once Snd.TS.OK, Timestamps in every non-<RST> segment (RFC 7323 §3.2).
* TSval: the clock value; an <RST> may instead carry zero (§5.2 SHOULD).
* TSecr with ACK set: TS.Recent (RFC 7323 §3.2 "MUST echo a recently received
  TSval", §4.3 rule 3), which the handshake set to the TSval of the peer's
  SYN segment; an <RST> may instead echo the TSval of the segment it answers
  (§5.2). The one case with no TSval to echo is a <SYN,ACK> with crossing
  SYNs where the peer's SYN carried none, which §3.2 still allows to carry
  TSopt; its TSecr is then not constrained. With ACK clear, TSecr is not
  constrained (it SHOULD be zero, §3.2).
* SACK-Permitted only in a SYN (RFC 2018 §2 "MUST NOT be sent on non-SYN
  segments"); SACK only if the peer's SYN carried SACK-Permitted (RFC 2018
  §4), with blocks per `SackOptionOk`.
* ACK set on every non-<RST> segment once established (§3.1).
* URG (§3.8.5): set exactly when urgent data is outstanding, that is SND.UP
  is ahead of SEG.SEQ ("The absence of this flag indicates that there is no
  urgent data outstanding"); then SEG.SEQ + urgent = SND.UP (MUST-62), so
  the pointer is past at least one octet. When SND.UP is 65536 or more
  octets ahead the 16-bit field cannot point to it and the RFCs in scope
  give no encoding, so the field is then not constrained.
* Data within the peer's window (RFC 7323 §2.4): an initial transmission
  within the window of the most recent <ACK> (rule 3); a first
  retransmission without regard to the window (rule 4); later
  retransmissions within that window (rule 5) or out of it by less than
  2^Rcv.Wind.Shift (rule 4, which names Rcv.Wind.Shift). A zero window may
  always be probed with new data or a retransmission (RFC 9293 §3.8.6.1,
  MUST-36: "at least one octet ... even if the send window is zero"). -/
def SendRules (ctx : SendContext) (s : Segment) : Prop :=
  let f := s.header.flags
  (∀ v ∈ s.mssValues, f.syn = true ∧ v + 20 ≤ ctx.mmsR) ∧
  (∀ c ∈ s.wsValues,
      f.syn = true ∧ (f.ack = true → ctx.peerInitialSyn (·.wsValues ≠ []) = true) ∧
      c = ctx.rcvShiftWanted ∧ ctx.rcvShiftWanted ≤ maxShift) ∧
  (if f.syn then s.header.window.toNat = min ctx.rcvWnd 65535
   else s.header.window.toNat = ctx.rcvWnd / 2 ^ ctx.rcvWindShift ∧
        ctx.rcvWnd / 2 ^ ctx.rcvWindShift < 65536) ∧
  (s.isSynAck = true → s.tsValues ≠ [] →
      ctx.peerInitialSyn (·.tsValues ≠ []) = true ∨
      (ctx.crossingSyns = true ∧ ctx.ourSynHadTs = true)) ∧
  (f.syn = false → f.rst = false → ctx.sndTsOk = true → s.tsValues ≠ []) ∧
  (∀ p ∈ s.tsValues,
      (p.1 = ctx.tsClockNow ∨ (f.rst = true ∧ p.1 = 0)) ∧
      (f.ack = true →
        (match ctx.ts with
         | some c => p.2 = c.st.tsRecent
         | none => s.isSynAck = true ∧ ctx.crossingSyns = true) ∨
        (f.rst = true ∧ some p.2 = ctx.replyToTsVal))) ∧
  (s.hasSackPermitted = true → f.syn = true) ∧
  (∀ bs ∈ s.sackValues,
      (match ctx.peerSyn with
       | some ps => ps.hasSackPermitted = true
       | none => False) ∧
      SackOptionOk ctx.sack s.header.ack bs) ∧
  (ctx.established = true → f.rst = false → f.ack = true) ∧
  (f.urg = true ↔ ∃ up, ctx.sndUp = some up ∧ lt32 s.header.seq up = true) ∧
  (∀ up, ctx.sndUp = some up → lt32 s.header.seq up = true →
      (up - s.header.seq).toNat < 65536 → s.header.urgent.toNat = (up - s.header.seq).toNat) ∧
  (s.data ≠ [] →
    match ctx.peerAckWindow with
    | none => True
    | some (a, w) =>
      let off := (s.firstDataSeq - a).toNat
      let inWin := off + s.data.length ≤ w
      (ctx.retransmission = 0 → inWin ∨ w = 0) ∧
      (2 ≤ ctx.retransmission → inWin ∨ off + s.data.length < w + 2 ^ ctx.rcvWindShift ∨ w = 0))

/-- A segment fit to send: correctly encoded, within the sending rules, its
data within the effective send MSS (MUST-16), from a context that agrees with
the connection's history. -/
def ValidOutgoing (net : Network) (ctx : SendContext) (seg : Segment) (bs : Bytes) : Prop :=
  Encodes net seg bs ∧ SendRules ctx seg ∧
  SegmentSizeOk ctx.sendMss ctx.mmsS ctx.ipOptionSize seg ∧ SendContextOk net ctx

/-! ## Sanity checks of the definitions against hand-built segments

A SYN from 10.0.0.1:12345 to 10.0.0.2:80, seq 1000, window 64240, with
MSS 1460, SACK-Permitted, Timestamps (1, 0), NOP and Window Scale 7. The
checksum 0x049b was computed outside Lean with the RFC 1071 algorithm. -/

private def exNet : Network := .ipv4 0x0a000001#32 0x0a000002#32

private def res {ε α : Type} : Except ε α → Sum ε α
  | .error e => .inl e
  | .ok a => .inr a

private def exSyn : Bytes :=
  [48, 57, 0, 80, 0, 0, 3, 232, 0, 0, 0, 0, 160, 2, 250, 240, 4, 155, 0, 0,
   2, 4, 5, 180, 4, 2, 8, 10, 0, 0, 0, 1, 0, 0, 0, 0, 1, 3, 3, 7]

#guard computedChecksum exNet exSyn == 0x049b
#guard match decode exNet exSyn with
  | .ok s => s.options == [.mss 1460, .sackPermitted, .timestamps 1 0, .windowScale 7] &&
      s.header.flags.syn && !s.header.flags.ack && s.header.dataOffset == 10 &&
      s.header.window == 64240 && s.data == [] && s.segLen == 1
  | .error _ => false
-- One flipped data bit breaks the checksum.
#guard res (decode exNet (exSyn.set 39 6) |>.map (·.options)) = .inl .badChecksum
#guard res (parseOptions [2, 4, 5]) = .inl (.illegalOptionLength 2)
#guard res (parseOptions [2, 3, 5, 0]) = .inl (.illegalOptionLength 2)
#guard res (parseOptions [30, 0]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [30, 1]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [30]) = .inl (.illegalOptionLength 30)
#guard res (parseOptions [0, 0, 1]) = .inl .nonZeroPadding
#guard res (parseOptions [1, 1, 3, 3, 15, 0, 0, 0]) = .inr [.windowScale 15]
#guard res (parseOptions [5, 10, 0, 0, 0, 1, 0, 0, 0, 2]) = .inr [.sack [⟨1, 2⟩]]
#guard res (parseOptions [5, 2]) = .inl (.illegalOptionLength 5)
#guard res (parseOptions [5, 6, 0, 0, 0, 1]) = .inl (.illegalOptionLength 5)
#guard res (parseOptions [4, 3, 0]) = .inl (.illegalOptionLength 4)
#guard effectiveShift 15 == 14
#guard lt32 0xffffffff 1 && !lt32 1 0xffffffff && !lt32 0 0x80000000 && !lt32 0x80000000 0
#guard maxSegmentLen exNet == 65515

end TcpSpec
