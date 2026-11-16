/-!
# TCP segment format and options, specified from the RFCs

Written from the RFC text alone (RFC 9293, RFC 7323), independent of any
implementation, so it can judge one.

## Scope

* RFC 9293 §3.1: the TCP header, every field, the checksum over the IPv4 and
  IPv6 pseudo-headers, the control bits, the data offset and the option area.
* RFC 9293 §3.2: the option framing (kind, length, data), End of Option List,
  No-Operation and Maximum Segment Size, with the rules for receiving unknown
  options (MUST-5, MUST-6, MUST-68) and illegal lengths (MUST-7), word
  alignment (MUST-64), padding after EOL (MUST-69), and MSS placement (MUST-65).
* RFC 9293 §3.7.1: what the MSS option means (MUST-14, MUST-15, MUST-16,
  MUST-67), since §3.2 points there for the option's meaning.
* RFC 9293 §3.1 / §3.4 / §3.8.5: what the sequence number, acknowledgment
  number, window and urgent pointer of a decoded segment mean (MUST-1, MUST-62).
* RFC 7323 §2: the Window Scale option, its format, where it may be sent,
  negotiation, the shift limit of 14, and how the window field is scaled.
* RFC 7323 §3, §4.3, §5: the Timestamps option, its format, where it may and
  must be sent, the TSecr echo rule, the TS.Recent update rule, PAWS (R1-R5),
  RST handling, the 24-day invalidation, and the timestamp clock
  requirements (§5.4).

## Left out, with the reason

* The connection state machine, segment acceptability tests, retransmission,
  congestion control and the user interface (RFC 9293 §3.3-§3.10): outside
  the assigned scope (header and options). The PAWS rules take "in window" and
  "advances SND.UNA" as inputs from that machine.
* SACK-Permitted and SACK (RFC 2018), TCP Fast Open (RFC 7413), MPTCP
  (RFC 8684), TCP-AO (RFC 5925), experimental options (RFC 6994): defined in
  RFCs outside the assigned set. Here they are options with a length field
  that the receiver ignores (MUST-6), and they decode as `TcpOption.unknown`
  with their bytes kept.
* IPv6 jumbograms (RFC 2675): outside the assigned RFCs. The IPv6
  pseudo-header length is still the full 32-bit field.
* Path MTU discovery, which RFC 7323 §5.7 requires of a PAWS
  implementation: an IP-layer mechanism with no TCP wire format.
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

/-! ## Checksum (RFC 9293 §3.1, "Checksum") -/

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

/-- The IP layer under the segment, with the addresses the pseudo-header
uses. -/
inductive Network where
  | ipv4 (src dst : BitVec 32)
  | ipv6 (src dst : BitVec 128)
deriving DecidableEq, Repr

/-- The protocol number of TCP (IANA), the PTCL of the IPv4 pseudo-header and
the Next Header of the IPv6 pseudo-header. -/
def protocolTcp : UInt8 := 6

/-- The pseudo-header for a segment of `tcpLen` octets.
IPv4 (§3.1, Figure 2): source, destination, zero, PTCL, TCP Length (16 bits;
an IPv4 datagram is at most 65535 octets, so it fits).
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

/-! ## Options (RFC 9293 §3.1 "Options", §3.2; RFC 7323 §2.2, §3.2) -/

/-- Option kinds this spec gives a meaning to. -/
def kindEol : UInt8 := 0
def kindNop : UInt8 := 1
def kindMss : UInt8 := 2
def kindWindowScale : UInt8 := 3
def kindTimestamps : UInt8 := 8

/-- A decoded option. EOL and NOP are layout and carry no meaning, so they do
not appear in the decoded list. -/
inductive TcpOption where
  /-- Kind 2, length 4: the maximum receive segment size of the sender
  (RFC 9293 §3.2). -/
  | mss (value : UInt16)
  /-- Kind 3, length 3: shift.cnt (RFC 7323 §2.2). Any value 0..255 decodes;
  a value above 14 is used as 14 (RFC 7323 §2.3, see `effectiveShift`). -/
  | windowScale (shiftCnt : UInt8)
  /-- Kind 8, length 10: TSval and TSecr (RFC 7323 §3.2). -/
  | timestamps (tsVal tsEcr : UInt32)
  /-- Any other kind, which must have a length field (MUST-68). The receiver
  ignores it without error (MUST-6). `data` is the option-data octets. -/
  | unknown (kind : UInt8) (data : Bytes)
deriving DecidableEq, Repr

/-- The fixed option-length of the kinds with a defined format: MSS is 4
(RFC 9293 §3.2), Window Scale is 3 (RFC 7323 §2.2), Timestamps is 10
(RFC 7323 §3.2). -/
def knownLength (k : UInt8) : Option Nat :=
  if k = kindMss then some 4
  else if k = kindWindowScale then some 3
  else if k = kindTimestamps then some 10
  else none

/-- The meaning of one framed option whose option-data is `data` (the
option-length already checked against `knownLength`). -/
def decodeOption (k : UInt8) (data : Bytes) : TcpOption :=
  if k = kindMss then .mss (UInt16.ofNat (be16At data 0))
  else if k = kindWindowScale then .windowScale (data.getD 0 0)
  else if k = kindTimestamps then .timestamps (UInt32.ofNat (be32At data 0)) (UInt32.ofNat (be32At data 4))
  else .unknown k data

/-- Why a segment is not a valid message. -/
inductive DecodeError where
  /-- Fewer than the 20 octets of the fixed header (§3.1). -/
  | tooShort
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
  a length different from the kind's fixed length. -/
  | illegalOptionLength (kind : UInt8)
  /-- An octet after End of Option List that is not zero (MUST-69). -/
  | nonZeroPadding
deriving DecidableEq, Repr

/-- Strict decoding of the option area: exactly the byte strings §3.1 and §3.2
allow, with the first error in option order.

* Kind 0 (EOL) ends the list; the rest of the area must be zeros (MUST-69).
* Kind 1 (NOP) is one octet; options need not be word aligned (MUST-64).
* Every other kind has a length octet counting kind, length and data
  (§3.1 case 2, MUST-68); it must be at least 2 and fit in the area, and for
  kinds 2, 3 and 8 it must equal 4, 3 and 10.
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
      else if (knownLength k).any (· ≠ len) then .error (.illegalOptionLength k)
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
* `skipWrongLength`: a framed option of a known kind with the wrong length
  may be passed over like an unknown option.
* `stopIllegal`: at a length that cannot be framed (none, below 2, past the
  end), the receiver may stop reading options. -/
inductive OptionsTolerated : Bytes → List TcpOption → Prop where
  | nil : OptionsTolerated [] []
  | eol (rest : Bytes) : OptionsTolerated (kindEol :: rest) []
  | nop {rest os} : OptionsTolerated rest os → OptionsTolerated (kindNop :: rest) os
  | option {k l body os} :
      k ≠ kindEol → k ≠ kindNop → 2 ≤ l.toNat → l.toNat - 2 ≤ body.length →
      (knownLength k).all (· = l.toNat) →
      OptionsTolerated (body.drop (l.toNat - 2)) os →
      OptionsTolerated (k :: l :: body) (decodeOption k (body.take (l.toNat - 2)) :: os)
  | skipWrongLength {k l body os} :
      k ≠ kindEol → k ≠ kindNop → 2 ≤ l.toNat → l.toNat - 2 ≤ body.length →
      (knownLength k).any (· ≠ l.toNat) →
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
checksum (exact match, MUST-3), options. -/
def decode (net : Network) (bs : Bytes) : Except DecodeError Segment :=
  if bs.length < fixedHeaderLen then .error .tooShort
  else
    let h := parseHeader bs
    if h.dataOffset < 5 then .error .dataOffsetTooSmall
    else if bs.length < 4 * h.dataOffset then .error .dataOffsetBeyondSegment
    else if h.checksum.toNat ≠ computedChecksum net bs then .error .badChecksum
    else
      match parseOptions (optionArea bs) with
      | .error e => .error e
      | .ok os => .ok { header := h, options := os, data := payload bs }

/-- Every error a segment has. The RFC fixes no order of checks, so a
receiver may report any one of them. Option errors need a sound header, and
are the first error of the strict option parse. -/
def HasError (net : Network) (bs : Bytes) : DecodeError → Prop
  | .tooShort => bs.length < fixedHeaderLen
  | .dataOffsetTooSmall => fixedHeaderLen ≤ bs.length ∧ (parseHeader bs).dataOffset < 5
  | .dataOffsetBeyondSegment =>
      fixedHeaderLen ≤ bs.length ∧ bs.length < 4 * (parseHeader bs).dataOffset
  | .badChecksum => fixedHeaderLen ≤ bs.length ∧ (parseHeader bs).checksum.toNat ≠ computedChecksum net bs
  | e =>
      fixedHeaderLen ≤ bs.length ∧ 5 ≤ (parseHeader bs).dataOffset ∧
      4 * (parseHeader bs).dataOffset ≤ bs.length ∧ parseOptions (optionArea bs) = .error e

/-- What a receiver does with the octets of one arriving segment. -/
inductive RxOutcome where
  | accept (seg : Segment)
  | drop (e : DecodeError)
  /-- Reset the connection: the procedure §3.1 suggests for an illegal option
  length (MUST-7). -/
  | reset (e : DecodeError)
deriving DecidableEq, Repr

/-- The outcomes allowed for octets `bs` arriving over `net`.

* Accept only with a sound header and a checksum equal to the computed one in
  ones' complement (MUST-3; 0x0000 and 0xFFFF are both zero), with every
  header field as decoded (reserved bits kept but ignored, §3.1), the data
  after the header, and an option list the receiver may take.
* Drop only for an error the segment has.
* Reset only for an illegal option length (MUST-7).

A segment with no error cannot be dropped or reset here, and is accepted
with exactly its strict decoding. -/
def Received (net : Network) (bs : Bytes) : RxOutcome → Prop
  | .accept seg =>
      fixedHeaderLen ≤ bs.length ∧ 5 ≤ (parseHeader bs).dataOffset ∧
      4 * (parseHeader bs).dataOffset ≤ bs.length ∧
      onesEq (parseHeader bs).checksum.toNat (computedChecksum net bs) = true ∧
      seg.header = parseHeader bs ∧ seg.data = payload bs ∧
      OptionsTolerated (optionArea bs) seg.options
  | .drop e => HasError net bs e
  | .reset e => (∃ k, e = .illegalOptionLength k) ∧ HasError net bs e

/-- Octets `bs` are a correctly generated segment `seg` over `net`: they
decode strictly to `seg` (so the checksum is exactly the computed one,
MUST-2, and the padding after EOL is zero, MUST-69), and the reserved bits
are zero (§3.1 "Must be zero in generated segments"). Option order and NOP
placement are free: they do not change the decoded list. -/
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

/-- A value read from options that may appear more than once. The RFCs give
no rule for duplicates, so a receiver may use any one of them; with none
present the option is absent. -/
def OptionChoice {α : Type} (vs : List α) (chosen : Option α) : Prop :=
  match chosen with
  | none => vs = []
  | some v => v ∈ vs

/-! ## Maximum Segment Size (RFC 9293 §3.2, §3.7.1) -/

inductive IpVersion where
  | v4
  | v6
deriving DecidableEq, Repr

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

/-! ## Timestamps (RFC 7323 §3, §4.3, §5) -/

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
  /-- False before the first TSval is recorded and after invalidation. -/
  tsRecentValid : Bool
  lastAckSent : UInt32
deriving DecidableEq, Repr

/-- 24 days in milliseconds (RFC 7323 §5.5). -/
def tsIdleLimitMs : Nat := 24 * 24 * 60 * 60 * 1000

/-- TS.Recent MUST be invalidated when the connection has been idle more
than 24 days (RFC 7323 §5.5). -/
def TsRecentValidityOk (idleMs : Nat) (st : TsState) : Prop :=
  tsIdleLimitMs < idleMs → st.tsRecentValid = false

/-- The TSval PAWS uses for a segment: one of its Timestamps options
(`OptionChoice`) when TSopt was negotiated, and none otherwise, since a TSopt
on a connection that did not negotiate it MUST be ignored (RFC 7323 §3.2). -/
def PawsTsInput (negotiated : Bool) (s : Segment) (tsVal : Option UInt32) : Prop :=
  if negotiated then OptionChoice (s.tsValues.map (·.1)) tsVal else tsVal = none

/-- What PAWS decides for an arriving segment (RFC 7323 §5.3). -/
inductive PawsVerdict where
  /-- R1: not acceptable; send an ACK and drop the segment. -/
  | rejectSendAck
  /-- R2: outside the window; normal TCP rejection. -/
  | outsideWindow
  /-- R4/R5: accept, in sequence or queued out of sequence. -/
  | accept
deriving DecidableEq, Repr

/-- Basic PAWS on a synchronized connection, run once when the segment first
arrives (RFC 7323 §5.3), before the regular acceptability check.
`tsVal` is the TSval chosen by `PawsTsInput`, `inWindow` the regular acceptability result.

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

/-- RFC 7323 §5.4: the clock is monotonic non-decreasing; it MUST tick at
least once for each 2^31 bytes sent (`bytesSent t` counts bytes sent by time
`t`); and its recycling time MUST be greater than MSL (fewer than 2^32 ticks
in any interval of `mslMs`). -/
def TsClockOk (c : TsClock) (bytesSent : Nat → Nat) (mslMs : Nat) : Prop :=
  (∀ t₁ t₂, t₁ ≤ t₂ → c.ticks t₁ ≤ c.ticks t₂) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → 2 ^ 31 ≤ bytesSent t₂ - bytesSent t₁ → c.ticks t₁ < c.ticks t₂) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → t₂ - t₁ ≤ mslMs → c.ticks t₂ - c.ticks t₁ < 2 ^ 32)

/-! ## Sending rules -/

/-- What the sender knows when it builds a segment. -/
structure SendContext where
  /-- MMS_R: the largest transport message it can receive (§3.7.1). -/
  mmsR : Nat
  /-- R: the shift it would like for its receive window (RFC 7323 §2.3). -/
  rcvShiftWanted : Nat
  /-- Rcv.Wind.Shift in force (R when scaling was negotiated, else 0). -/
  rcvWindShift : Nat
  /-- RCV.WND, the receive window it offers, in octets. -/
  rcvWnd : Nat
  /-- The peer's initial <SYN> carried Window Scale. -/
  peerSynHadWs : Bool
  /-- The peer's initial <SYN> carried Timestamps. -/
  peerSynHadTs : Bool
  /-- This side's initial <SYN> carried Timestamps. -/
  ourSynHadTs : Bool
  /-- The SYNs crossed (simultaneous open), RFC 7323 §3.2. -/
  crossingSyns : Bool
  /-- Snd.TS.OK (RFC 7323 §3.2). -/
  sndTsOk : Bool
  /-- TS.Recent (RFC 7323 §4.3). -/
  tsRecent : UInt32
  /-- The current value of this side's timestamp clock (RFC 7323 §3.2). -/
  tsClockNow : UInt32
  /-- For an <RST> sent in reply to a segment: that segment's TSval
  (RFC 7323 §5.2). -/
  replyToTsVal : Option UInt32
  /-- The connection is established (§3.1 "Acknowledgment Number"). -/
  established : Bool
  /-- SND.UP, if urgent data is pending (§3.8.5, §3.10.2). -/
  sndUp : Option UInt32

/-- The rules a generated segment must meet beyond its encoding.

* MSS only in SYN segments (MUST-65), value at most MMS_R - 20 (MUST-67).
* Window Scale only in a SYN; in a <SYN,ACK> only if the peer's initial
  <SYN> carried one; shift.cnt = R and R ≤ 14 (RFC 7323 §2.2, §2.3).
* Window field: in a SYN segment not scaled, the offered window itself;
  otherwise RCV.WND >> Rcv.Wind.Shift (RFC 7323 §2.2, §2.3).
* Timestamps in a <SYN,ACK> only if the peer's initial <SYN> carried one, or
  the SYNs crossed and one of them carried one (RFC 7323 §3.2).
* Once Snd.TS.OK, Timestamps in every non-<RST> segment (RFC 7323 §3.2).
* TSval: the clock value; an <RST> may instead carry zero (§5.2 SHOULD).
* TSecr with ACK set: TS.Recent (RFC 7323 §3.2, §4.3 rule 3); an <RST> may
  instead echo the TSval of the segment it answers (§5.2). With ACK clear,
  TSecr is not constrained (it SHOULD be zero, §3.2).
* ACK set on every non-<RST> segment once established (§3.1).
* With URG set, the urgent field is a positive offset with
  SEG.SEQ + urgent = SND.UP (§3.1, MUST-62). -/
def SendRules (ctx : SendContext) (s : Segment) : Prop :=
  let f := s.header.flags
  (∀ v ∈ s.mssValues, f.syn = true ∧ v + 20 ≤ ctx.mmsR) ∧
  (∀ c ∈ s.wsValues,
      f.syn = true ∧ (f.ack = true → ctx.peerSynHadWs = true) ∧
      c = ctx.rcvShiftWanted ∧ ctx.rcvShiftWanted ≤ maxShift) ∧
  (if f.syn then s.header.window.toNat = ctx.rcvWnd
   else s.header.window.toNat = ctx.rcvWnd / 2 ^ ctx.rcvWindShift ∧
        ctx.rcvWnd / 2 ^ ctx.rcvWindShift < 65536) ∧
  (s.isSynAck = true → s.tsValues ≠ [] →
      ctx.peerSynHadTs = true ∨ (ctx.crossingSyns = true ∧ ctx.ourSynHadTs = true)) ∧
  (f.syn = false → f.rst = false → ctx.sndTsOk = true → s.tsValues ≠ []) ∧
  (∀ p ∈ s.tsValues,
      (p.1 = ctx.tsClockNow ∨ (f.rst = true ∧ p.1 = 0)) ∧
      (f.ack = true →
        p.2 = ctx.tsRecent ∨ (f.rst = true ∧ some p.2 = ctx.replyToTsVal))) ∧
  (ctx.established = true → f.rst = false → f.ack = true) ∧
  (f.urg = true →
      0 < s.header.urgent.toNat ∧ ctx.sndUp = some (s.header.seq + UInt32.ofNat s.header.urgent.toNat))

/-- A segment fit to send: correctly encoded and within the sending rules. -/
def ValidOutgoing (net : Network) (ctx : SendContext) (seg : Segment) (bs : Bytes) : Prop :=
  Encodes net seg bs ∧ SendRules ctx seg

/-- A segment's data fits the effective send MSS (MUST-16), given its own
header size and the IP option size. -/
def SegmentSizeOk (sendMss mmsS ipOptionSize : Nat) (s : Segment) : Prop :=
  s.data.length ≤ effSndMss sendMss mmsS (4 * s.header.dataOffset) ipOptionSize

/-- TSvals sent on one connection never go back in the modular order
(RFC 7323 §5.2, §5.4): each sent non-<RST> TSval is not less than the one
before it. -/
def TsValsMonotonic : List UInt32 → Prop
  | a :: b :: rest => lt32 b a = false ∧ TsValsMonotonic (b :: rest)
  | _ => True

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
  | .ok s => s.options == [.mss 1460, .unknown 4 [], .timestamps 1 0, .windowScale 7] &&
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
#guard effectiveShift 15 == 14
#guard lt32 0xffffffff 1 && !lt32 1 0xffffffff && !lt32 0 0x80000000 && !lt32 0x80000000 0

end TcpSpec
