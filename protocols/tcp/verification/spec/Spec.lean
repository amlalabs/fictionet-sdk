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
  RFC 7323 §2.4 rule 1 and PAWS rule R2 are stated over, and the RCV.WND = 0
  allowance for control fields.
* RFC 9293 §3.4.1, §3.5.2, §3.10.5, §3.10.7.1-§3.10.7.4 and MUST-13, MUST-40:
  what an arriving segment makes this side do and send. The reset for a
  segment in CLOSED and in LISTEN; in SYN-SENT the reset for a bad ACK, the
  reset by an <RST>, the <SYN,ACK> or the ACK completing the open; in
  SYN-RECEIVED and later the ACK for an unacceptable segment (and PAWS R1),
  the RST, SYN and ACK checks with and without the RFC 5961 mitigations
  (challenge ACK, ACK range check), the reset for a bad ACK in SYN-RECEIVED,
  the return to LISTEN; the exact fields of every such reply; SND.UNA,
  SND.NXT and the send window update (SND.WL1, SND.WL2); the clock-driven
  ISN (MUST-8); the reset ABORT sends; when the connection may be deleted,
  with TIME-WAIT held for 2 MSL (MUST-13); ACKs for taken data and FIN within
  0.5 seconds (MUST-40).
* RFC 7323 §2: the Window Scale option, its format, where it may be sent,
  negotiation, the shift limit of 14, how the window field is scaled, and the
  window retraction rules of §2.4 (rules 1, 3, 4 and 5).
* RFC 7323 §3, §4, §5: the Timestamps option, its format, where it may and
  must be sent, the TSecr echo rule, TS.Recent initialization from the
  handshake (§5.2, Appendix D), the TS.Recent update rule, PAWS (R1-R5), RST
  handling, the 24-day invalidation (§5.5), and the timestamp clock
  requirements (§4.1, §5.4), which every sent TSval must meet.
* RFC 2018 §2-§4 and §8: SACK-Permitted and SACK, their formats, where they
  may be sent, and the MUST rules on the blocks a data receiver reports,
  including a receiver that discards data it has reported.
* RFC 3168 §6.1.1-§6.1.6: ECN for TCP. ECN-setup SYN and <SYN,ACK>, when an
  ECN-setup <SYN,ACK> may be sent, when ECT may be set in the IP header of a
  sent segment (never on SYN segments, pure ACKs, retransmissions or window
  probes), the CWR rule for the sender, and the ECN-Echo rule for the
  receiver (set ECE from a CE mark until a CWR arrives).

## How the sending and receiving rules are stated

The rules that depend on the connection's past (TS.Recent, the negotiated
shifts and Snd.TS.OK, Last.ACK.sent, the windows announced, which octets are
retransmissions, the ECN state) are stated over the connection's actual log
(`Event`): every segment sent and received in order, with times, the IP ECN
marks, the receiver's decision and action on each arrival, and the deletion
of the connection. Every value the rules use is computed from that log, and
each logged decision must itself meet the receiving rules (`RecvOk`). A
reply the RFC requires is owed by the arrival and must be the next segment
sent (`owedReplies`, `ReplyOk`). `ValidOutgoing` judges a new segment
against the whole log before it (`ValidTrace`); `ValidFinishedTrace` also
requires that nothing is left owed. The only inputs that do not come from the
log are local ones with no wire rule of their own: RCV.WND, MMS_S, the IP
option size, SND.UP, the queue of out-of-order octets (bounded by what
actually arrived), congestion window reductions, MMS_R, the R this side
wants, its timestamp clock (`TsClockOk`), its ISN clock and offset
(`IsnClockOk`), and which RFC 5961 mitigations it implements (`LocalConfig`).
One log is one connection; segments that match no connection, or reach a
listening socket without opening one, are judged by `ClosedOk` and
`ListenOk`.

## Left out, with the reason

* When and how much this side chooses to send, beyond the rules above:
  retransmission timing (RFC 9293 §3.8.1, RFC 6298), the R1 and R2
  retransmission thresholds (§3.8.3), keep-alives (§3.8.4), Nagle and the
  sender's SWS avoidance (§3.7.4, §3.8.6.2.1), the receiver's SWS avoidance
  rule for how RCV.WND grows against its buffer (§3.8.6.2.2), zero-window
  probe timing (§3.8.6.1), congestion control (RFC 5681), and the user
  interface (§3.9). These sections are outside the scope this spec was given
  (RFC 9293 §3.1-§3.2 and RFC 7323, plus the reply rules those depend on,
  listed in Scope); they belong to the TCP engine's own spec. Here RCV.WND
  and the congestion window reductions are inputs; in particular RFC 3168
  §6.1.2 on how the congestion window reacts to ECE is congestion control,
  and the reductions appear in the log as `Event.cwndReduced`, which the CWR
  rule is stated over. A deletion for a timeout is allowed except in
  TIME-WAIT.
* The RTTM rule (RFC 7323 §4.1) and RTO updating (§4.2): they govern the RTT
  estimate, whose only effect on the wire is retransmission timing, listed
  above. The §5.2 rule that an <RST>'s Timestamps option MUST NOT update
  connection state is stated for TS.Recent (`paws`, `pawsRecords`).
* MUST-9 (F() of the ISN "MUST NOT be computable from the outside"): a
  secrecy property of the function, not of any log; `isnOffset` is any
  function of the connection's addresses and ports.
* The security/compartment checks of §3.10.7.2-§3.10.7.4: they compare the
  IPv4 Security option, which a stock stack does not send, so every segment
  matches and no reset follows.
* MAY-2 condition (2) and the timestamp-based TIME-WAIT SYN handling of
  RFC 6191: they relate two connection logs, the old incarnation and the new
  one, and every rule here is over one connection's log. Condition (1) is
  stated as `ReopenIsnOk`.
* The state-specific details that do not change what goes on the wire: the
  signals to the user, the URG bookkeeping RCV.UP, and the processing order
  of queued segments beyond MUST-58 and MUST-59 (one ACK may answer them
  all, `owedStep`).
* Accurate ECN, which redefines the CWR, ECE and reserved bit 8 feedback: an
  extension that changes the meaning of the bits; stock Linux in its default
  setting (tcp_ecn = 2) answers with RFC 3168 ECN only. Here the bits keep
  their RFC 3168 meaning and bit 8 is a reserved bit.
* The ECN nonce (RFC 3540): Historic.
* RFC 2018 §5, how a data sender uses SACK blocks to choose
  retransmissions, and the §8 rule that "the sender MUST NOT discard data
  before it is acknowledged by the Acknowledgment Number field": both are
  retransmission strategy, listed above. The §8 rules on the blocks a
  receiver that discards data reports are stated (`SackState.reported`).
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
decode strictly to `seg` (so the length fits the IP layer and the padding
after EOL is zero, MUST-69), the reserved bits are zero (§3.1 "Must be zero
in generated segments"), and the checksum field holds exactly the computed
checksum (§3.1 "the 16-bit ones' complement of the ones' complement sum",
MUST-2). The receiver's check (`checksumOk`) also takes 0xFFFF for 0x0000,
since both are ones' complement zero; a sender must write the one value the
definition gives. Option order and NOP placement are free: they do not change
the decoded list. -/
def Encodes (net : Network) (seg : Segment) (bs : Bytes) : Prop :=
  decode net bs = .ok seg ∧ seg.header.reserved = 0 ∧
  (parseHeader bs).checksum.toNat = computedChecksum net bs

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
* Otherwise it is not (Table 6). With RCV.WND = 0, §3.10.7.4 says "no
  segments will be acceptable, but special allowance should be made to
  accept valid ACKs, URGs, and RSTs": that allowance covers only the control
  fields of the segment, not its data or its TSval, so it does not make the
  segment in window. It is part of `ActionOk`. -/
def InWindowOk (rw : RcvWindow) (s : Segment) (inWindow : Bool) : Prop :=
  inWindow = true ↔
    (acceptable rw.rcvNxt rw.rcvWnd s = true ∨ ∃ p ∈ rw.sentAcks, acceptable p.1 p.2 s = true)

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

/-- The send window a received segment offers: the window field unscaled in
a SYN segment, otherwise shifted left by Snd.Wind.Shift (RFC 7323 §2.2,
§2.3); always unsigned (MUST-1). -/
def peerWindow (s : Segment) (sndShift : Nat) : Nat :=
  if s.isSyn then s.header.window.toNat else s.header.window.toNat * 2 ^ sndShift

/-! ## Timestamps (RFC 7323 §3, §4, §5) -/

/-- TSecr is valid only if ACK is set; otherwise the receiver MUST ignore it
(RFC 7323 §3.2). -/
def tsEcrMeaningful (s : Segment) : Bool := s.header.flags.ack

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

/-- The TSval PAWS uses for a segment: when TSopt was negotiated, one of its
Timestamps options, or none if it has none; none otherwise, since a TSopt on
a connection that did not negotiate it MUST be ignored (RFC 7323 §3.2). The
RFCs give no rule for a segment carrying more than one Timestamps option
(RFC 7323 §4.3 "choose only one of the TSvals" is about options in several
segments received before a reply), so which one is used is left open
(`OptionChoice`). -/
def PawsTsInput (negotiated : Bool) (s : Segment) (tsVal : Option UInt32) : Prop :=
  if negotiated then OptionChoice (s.tsValues.map (·.1)) tsVal else tsVal = none

/-- What PAWS decides for an arriving segment (RFC 7323 §5.3), or the
silent drop of a segment missing its TSopt (§3.2). -/
inductive PawsVerdict where
  /-- R1: not acceptable; send an ACK and drop the segment (the ACK is owed,
  `demandedReply`). -/
  | rejectSendAck
  /-- R2: outside the window; normal TCP rejection (`ActionOk`). -/
  | outsideWindow
  /-- R4/R5: accept, in sequence or queued out of sequence. -/
  | accept
  /-- RFC 7323 §3.2: "If a non-<RST> segment is received without a TSopt, a
  TCP SHOULD silently drop the segment" (`missingTs`). -/
  | dropMissingTs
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


/-- The sender's timestamp clock (RFC 7323 §5.4): `ticks t` is the number of
ticks at time `t` (ms), and TSval at time `t` is `offset + ticks t` modulo
2^32 (a per-connection offset is allowed, §5.4). -/
structure TsClock where
  ticks : Nat → Nat
  offset : Nat

def TsClock.value (c : TsClock) (t : Nat) : UInt32 := UInt32.ofNat (c.offset + c.ticks t)

/-- RFC 7323 §4.1: "Values of this clock MUST be at least approximately
proportional to real time". The RFC does not quantify "approximately", so the
tolerance is a parameter that a statement using this spec must name: there is
a rate of `num / den` ticks per ms such that, over every interval, the ticks
counted differ from the rate times the elapsed time by at most one tick plus
`tolPpm` parts per million of the ideal count. -/
def TsClockProportional (c : TsClock) (tolPpm : Nat) : Prop :=
  ∃ num den : Nat, 0 < num ∧ 0 < den ∧
    ∀ t₁ t₂, t₁ ≤ t₂ →
      let dTicks := c.ticks t₂ - c.ticks t₁
      let dt := t₂ - t₁
      dTicks * den * 1000000 ≤ dt * num * 1000000 + den * 1000000 + tolPpm * dt * num ∧
      dt * num * 1000000 ≤ dTicks * den * 1000000 + den * 1000000 + tolPpm * dt * num

/-- MSL, 2 minutes (RFC 9293 §3.4.1: "For this specification the MSL is
taken to be 2 minutes"), in ms. -/
def mslMs : Nat := 2 * 60 * 1000

/-- RFC 7323 §4.1 and §5.4: the clock is approximately proportional to real
time (within `tolPpm`); monotonic non-decreasing (§5.4 "a strong monotonicity
requirement on the sender's timestamp clock"); it MUST tick at least once for
each 2^31 bytes sent (`bytesSent t` counts bytes sent by time `t`); and its
recycling time MUST be greater than MSL (fewer than 2^32 ticks in any
interval of `mslMs`).

Sent TSvals are this clock's value at the time of sending (`SendRules`), so
they never go back in the clock's own count. Compared in the modular order of
§5.2, two of them are in order whenever fewer than 2^31 ticks lie between
them; after a longer idle time the modular order wraps, which §5.5 handles by
invalidation, so the spec does not require the modular order across such a
gap. -/
def TsClockOk (c : TsClock) (tolPpm : Nat) (bytesSent : Nat → Nat) (mslMs : Nat) : Prop :=
  TsClockProportional c tolPpm ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → c.ticks t₁ ≤ c.ticks t₂) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → 2 ^ 31 ≤ bytesSent t₂ - bytesSent t₁ → c.ticks t₁ < c.ticks t₂) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → t₂ - t₁ ≤ mslMs → c.ticks t₂ - c.ticks t₁ < 2 ^ 32)

/-! ## SACK (RFC 2018 §3, §4, §8) -/

/-- The segment that triggered an ACK: its first data sequence number, its
data length, and whether it advanced the Acknowledgment Number. -/
structure AckTrigger where
  firstSeq : UInt32
  len : Nat
  advancedAck : Bool
deriving DecidableEq, Repr

/-- What the data receiver has when it builds a SACK option: `held x` is
true when octet `x` has been received and is still queued above RCV.NXT, and
`trigger` is the newest segment, the one that triggered this ACK. -/
structure SackState where
  held : UInt32 → Bool
  trigger : Option AckTrigger

/-- Octet `x` belongs to the newest segment, which did not advance the
Acknowledgment Number. -/
def SackState.newest (st : SackState) (x : UInt32) : Bool :=
  match st.trigger with
  | some tr => !tr.advancedAck && inRange32 tr.firstSeq tr.len x
  | none => false

/-- Octet `x` may be reported: it is held, or it belongs to the newest
segment. RFC 2018 §8 lets the receiver discard queued data, and then: "Even
if the newest segment is going to be discarded ... the first SACK block MUST
report, at a minimum, the left and right edges of the newest segment", and
"Except for the newest segment, all SACK blocks MUST NOT report any old data
which is no longer actually held by the receiver". Without discarding, the
newest segment is held and this is `held`. -/
def SackState.reported (st : SackState) (x : UInt32) : Bool := st.held x || st.newest x

/-- One reported block (RFC 2018 §3): it is non-empty, lies above the
Acknowledgment Number ("non-contiguous blocks of data that have been received
and queued"), every octet in it may be reported, and it is "contiguous and
isolated": the octets at Left Edge - 1 and at Right Edge are not. (With data
discarded under §8, "have not been received" is read over what is still
reported, since §8 forbids reporting discarded data.) -/
def SackBlockOk (st : SackState) (ack : UInt32) (b : SackBlock) : Prop :=
  lt32 b.left b.right = true ∧ lt32 ack b.left = true ∧
  (∀ x : UInt32, inRange32 b.left (b.right - b.left).toNat x = true → st.reported x = true) ∧
  st.reported (b.left - 1) = false ∧ st.reported b.right = false

/-- The blocks of one SACK option (RFC 2018 §4, §8): every block meets
`SackBlockOk`, and the first one "MUST specify the contiguous block of data
containing the segment which triggered this ACK, unless that segment advanced
the Acknowledgment Number field in the header" (§8: "The first SACK block MUST
reflect the newest segment"): it contains every octet of that segment at or
above the Acknowledgment Number. Blocks after the first may be in any
order. -/
def SackOptionOk (st : SackState) (ack : UInt32) : List SackBlock → Prop
  | [] => False
  | first :: rest =>
      SackBlockOk st ack first ∧ (∀ b ∈ rest, SackBlockOk st ack b) ∧
      match st.trigger with
      | some tr =>
          tr.advancedAck = false →
          ∀ y, inRange32 tr.firstSeq tr.len y = true → le32 ack y = true →
            inRange32 first.left (first.right - first.left).toNat y = true
      | none => True

/-! ## ECN (RFC 3168 §6.1) -/

/-- An ECN-setup SYN: a SYN without ACK, with ECE and CWR set; an ECN-setup
<SYN,ACK>: ECE set and CWR clear (RFC 3168 §6.1.1). Every other SYN or
<SYN,ACK> is non-ECN-setup. -/
def Segment.isEcnSetupSyn (s : Segment) : Bool :=
  s.isInitialSyn && s.header.flags.ece && s.header.flags.cwr

def Segment.isEcnSetupSynAck (s : Segment) : Bool :=
  s.isSynAck && s.header.flags.ece && !s.header.flags.cwr

def Segment.isEcnSetup (s : Segment) : Bool := s.isEcnSetupSyn || s.isEcnSetupSynAck

/-- A SYN or <SYN,ACK> that is not ECN-setup. -/
def Segment.isNonEcnSetup (s : Segment) : Bool := s.isSyn && !s.isEcnSetup

/-! ## Replies fixed by the RFC (RFC 9293 §3.5.2, §3.10.7) -/

/-- `r` is the reset §3.5.2 prescribes for the offending segment `s`
("If the incoming segment has the ACK bit set, the reset takes its sequence
number from the ACK field of the segment; otherwise, the reset has sequence
number zero and the ACK field is set to the sum of the sequence number and
segment length of the incoming segment"): `<SEQ=SEG.ACK><CTL=RST>` or
`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` (also §3.10.7.1). -/
def RstFormOk (s r : Segment) : Prop :=
  r.header.flags.rst = true ∧ r.header.flags.syn = false ∧ r.header.flags.fin = false ∧
  r.header.flags.urg = false ∧
  if s.header.flags.ack then
    r.header.flags.ack = false ∧ r.header.seq = s.header.ack
  else
    r.header.flags.ack = true ∧ r.header.seq = 0 ∧
    r.header.ack = s.header.seq + UInt32.ofNat s.segLen

/-- CLOSED state (§3.10.7.1): a segment that matches no connection. An
<RST> is discarded; any other segment is answered with the reset of
`RstFormOk`. `reply` is the segment sent in response, if any. -/
def ClosedOk (s : Segment) (reply : Option Segment) : Prop :=
  if s.header.flags.rst then reply = none else ∃ r, reply = some r ∧ RstFormOk s r

/-- What a listening socket does with an arriving segment (§3.10.7.2). -/
inductive ListenOutcome where
  /-- Dropped with no reply. -/
  | ignore
  /-- Answered with this segment. -/
  | reply (r : Segment)
  /-- A connection starts; its log begins with this segment (the log rules
  then require the <SYN,ACK>). -/
  | opens
deriving DecidableEq, Repr

/-- LISTEN (§3.10.7.2): "An incoming RST should be ignored"; "An acceptable
reset segment should be formed for any arriving ACK-bearing segment",
`<SEQ=SEG.ACK><CTL=RST>`; a SYN opens a connection; anything else is dropped
("Drop the segment and return"). -/
def ListenOk (s : Segment) : ListenOutcome → Prop
  | .ignore =>
      s.header.flags.rst = true ∨
      (s.header.flags.rst = false ∧ s.header.flags.ack = false ∧ s.header.flags.syn = false)
  | .reply r => s.header.flags.rst = false ∧ s.header.flags.ack = true ∧ RstFormOk s r
  | .opens =>
      s.header.flags.rst = false ∧ s.header.flags.ack = false ∧ s.header.flags.syn = true

/-- A reply a received segment owes, sent as the next segment. -/
inductive Reply where
  /-- `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>` with no data (§3.5.2 group 3 "an
  empty acknowledgment segment (without any user data)"; §3.10.7.4 first,
  second, fourth and fifth checks; RFC 7323 §5.3 R1). `rcvNxt` is RCV.NXT
  when the segment that owes it arrived. -/
  | ack (rcvNxt : UInt32)
  /-- `<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>` completing an active open, which
  "Data or controls that were queued for transmission MAY" join
  (§3.10.7.3 fourth check). -/
  | ackData
  /-- `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>` (§3.10.7.2 third check,
  §3.10.7.3 fourth check). -/
  | synAck
  /-- The reset of `RstFormOk` for the offending segment (§3.10.7.3 first
  check, §3.10.7.4 fourth and fifth checks). -/
  | rst (offending : Segment)
deriving DecidableEq, Repr

def Reply.isAck : Reply → Bool
  | .ack _ | .ackData => true
  | _ => false

/-! ## The connection's log -/

/-- What the receiver did with an arriving segment after the PAWS and
acceptability verdict (RFC 9293 §3.10.7, RFC 7323 §3.2, §5.3). `ActionOk`
says which actions are allowed, `demandedReply` which reply each one owes. -/
inductive RxAction where
  /-- Dropped with no reply. -/
  | dropSilent
  /-- Dropped; `Reply.ack` owed. -/
  | replyAck
  /-- Dropped; the reset of `RstFormOk` owed; the connection stays. -/
  | replyRst
  /-- The reset of `RstFormOk` owed, then the connection is closed (a SYN in
  window without the RFC 5961 mitigation, §3.10.7.4 fourth check: "send a
  reset ... enter the CLOSED state"). -/
  | rstClose
  /-- The connection is reset by this <RST> and closed (§3.10.7.3 second
  check, §3.10.7.4 second check). -/
  | reset
  /-- SYN-RECEIVED after a passive OPEN returns to LISTEN (§3.10.7.4 second
  and fourth checks); this connection's log ends. -/
  | toListen
  /-- A new SYN reopens the connection directly from TIME-WAIT (MAY-2); this
  connection's log ends. -/
  | reopen
  /-- Processed: its ACK, URG, data and FIN (§3.10.7.2 third check,
  §3.10.7.3 fourth check, §3.10.7.4 fifth to eighth checks). -/
  | process
deriving DecidableEq, Repr

/-- What the receiver decided for one arriving segment, with the receive
state it tested the segment against. `RecvOk` says which decisions are
allowed. -/
structure RxDecision where
  /-- RCV.NXT when the segment arrived. -/
  rcvNxt : UInt32
  /-- RCV.WND in octets when the segment arrived. -/
  rcvWnd : Nat
  /-- The acceptability verdict (`InWindowOk`). -/
  inWindow : Bool
  /-- The TSval used: for a handshake SYN the one saved in TS.Recent, else
  the one PAWS uses (`PawsTsInput`). -/
  tsVal : Option UInt32
  /-- TS.Recent was invalidated before PAWS ran (RFC 7323 §5.5). -/
  invalidate : Bool
  /-- The PAWS and acceptability verdict (`rxEffect`, or the silent drop of
  RFC 7323 §3.2). -/
  verdict : PawsVerdict
  /-- What was done with the segment (`ActionOk`). -/
  action : RxAction
  /-- A CE mark on this segment was taken as congestion (RFC 3168 §6.1.3). -/
  ceHonored : Bool
deriving DecidableEq, Repr

/-- The local inputs of one sent segment: values with no wire rule of their
own (see the header). -/
structure SendLocal where
  /-- RCV.WND, the receive window offered, in octets. -/
  rcvWnd : Nat
  /-- MMS_S: the largest transport message it may send (RFC 9293 §3.7.1). -/
  mmsS : Nat
  /-- IPoptionsize: the IPv4 options or IPv6 extension headers sent with the
  segment (§3.7.1). -/
  ipOptionSize : Nat
  /-- SND.UP, if urgent data has been sent by the user (§3.8.5, §3.10.2). -/
  sndUp : Option UInt32
  /-- The out-of-order queue: octets received and queued above RCV.NXT
  (RFC 2018 §4). The receiver may discard queued octets, even ones it has
  reported in a SACK option (RFC 2018 §8, "The data receiver MAY elect not
  to keep data which it has reported in a SACK option"), but can hold only
  octets that arrived (`SendRules`). -/
  held : UInt32 → Bool

/-- A segment this side sent at time `t` (ms): its octets, the segment they
encode, whether the IP header carried an ECT codepoint (RFC 3168 §5), and
the local inputs. -/
structure Tx where
  t : Nat
  bytes : Bytes
  seg : Segment
  ect : Bool
  loc : SendLocal

/-- A segment that arrived at time `t` and that the receiver accepted as a
segment (`Received net bytes (.accept seg)`; dropped or reset octets leave
no entry): whether the IP header carried CE (RFC 3168 §5), and the
receiver's decision. -/
structure Rx where
  t : Nat
  bytes : Bytes
  seg : Segment
  ce : Bool
  d : RxDecision

/-- The segment's data and FIN were taken: in window, kept by PAWS, and
processed. -/
def Rx.taken (r : Rx) : Bool := r.d.verdict == .accept && r.d.action == .process

/-- Why this side deleted the connection (RFC 9293 §3.10.5, §3.10.7.4,
§3.10.8). -/
inductive CloseCause where
  /-- The user's ABORT (§3.10.5), or the stack resetting the connection
  itself (MUST-7, SHLD-3), in the manner of ABORT. -/
  | abort
  /-- The user timeout or the retransmission limit (§3.8.3, §3.10.8). -/
  | timeout
  /-- LAST-ACK: "If our FIN is now acknowledged, delete the TCB" (§3.10.7.4
  fifth check). -/
  | finished
  /-- The time-wait timeout (§3.10.8, MUST-13). -/
  | timeWaitDone
deriving DecidableEq, Repr

/-- One entry of the log. -/
inductive Event where
  | sent (x : Tx)
  | received (x : Rx)
  /-- The congestion window was reduced at time `t`, for a retransmit
  timeout, a Fast Retransmit or an ECN-Echo (RFC 3168 §6.1.2). -/
  | cwndReduced (t : Nat)
  /-- This side deleted the connection at time `t` (it enters CLOSED). -/
  | closed (t : Nat) (cause : CloseCause)

def Event.time : Event → Nat
  | .sent x => x.t
  | .received x => x.t
  | .cwndReduced t => t
  | .closed t _ => t

def Event.tx? : Event → Option Tx
  | .sent x => some x
  | _ => none

def Event.rx? : Event → Option Rx
  | .received x => some x
  | _ => none

/-- Segments sent, oldest first. -/
def txs (tr : List Event) : List Tx := tr.filterMap Event.tx?

/-- Segments received, oldest first. -/
def rxs (tr : List Event) : List Rx := tr.filterMap Event.rx?

def withPrefixAux (acc : List Event) : List Event → List (List Event × Event)
  | [] => []
  | e :: r => (acc, e) :: withPrefixAux (acc ++ [e]) r

/-- Every entry with the entries before it. -/
def withPrefix (tr : List Event) : List (List Event × Event) := withPrefixAux [] tr

/-- Times never go back. -/
def TimesOk : List Event → Prop
  | a :: b :: rest => a.time ≤ b.time ∧ TimesOk (b :: rest)
  | _ => True

/-- The peer's SYN segment: the first SYN segment received and processed
(its initial <SYN> on the passive side or with crossing SYNs, its <SYN,ACK>
on the active side). IRS, RCV.NXT, TS.Recent and SendMSS start from it
(§3.10.7.2, §3.10.7.3). -/
def peerSyn (tr : List Event) : Option Rx :=
  (rxs tr).find? fun r => r.seg.isSyn && r.d.action == .process

/-- The peer's handshake SYN segments: its first initial <SYN> and its
first <SYN,ACK>, those it sent. With crossing SYNs there are both. -/
def peerSyns (tr : List Event) : List Segment :=
  [(rxs tr).find? (·.seg.isInitialSyn), (rxs tr).find? (·.seg.isSynAck)].filterMap
    fun r? => r?.map (·.seg)

/-- The first received initial <SYN>, if any. -/
def peerInitialSyn (tr : List Event) : Option Segment :=
  ((rxs tr).find? (·.seg.isInitialSyn)).map (·.seg)

/-- A received handshake SYN: the first initial <SYN> or the first
<SYN,ACK> received, coming after `p`. -/
def isHandshakeSyn (p : List Event) (x : Rx) : Bool :=
  (x.seg.isInitialSyn && !(rxs p).any (·.seg.isInitialSyn)) ||
  (x.seg.isSynAck && !(rxs p).any (·.seg.isSynAck))

/-- This side's SYN segments, every transmission. -/
def ourSyns (tr : List Event) : List Segment := ((txs tr).map (·.seg)).filter (·.isSyn)

/-- Both sides have sent a SYN segment. -/
def handshakeSeen (tr : List Event) : Bool := (peerSyn tr).isSome && !(ourSyns tr).isEmpty

/-- Crossing SYNs (simultaneous open, RFC 7323 §3.2): this side sent an
initial <SYN> and received one. -/
def crossingSyns (tr : List Event) : Bool :=
  (ourSyns tr).any (·.isInitialSyn) && (rxs tr).any (·.seg.isInitialSyn)

/-- The connection came from a passive OPEN: this side never sent an initial
<SYN> (§3.10.7.4 "initiated with a passive OPEN (i.e., came from the LISTEN
state)"). -/
def passiveOpen (tr : List Event) : Bool := !(ourSyns tr).any (·.isInitialSyn)

/-! ## What the handshake agreed -/

/-- What the handshake fixed: SendMSS, Snd.Wind.Shift, Rcv.Wind.Shift and
Snd.TS.OK. One value per connection, which every prefix of the log must
allow (`AgreedOk`); the rules use it once both sides have sent a SYN. -/
structure Agreed where
  sendMss : Nat
  rcvShift : Nat
  sndShift : Nat
  tsOk : Bool
deriving DecidableEq, Repr

/-- The values the log allows.

* SendMSS from the peer's SYN segment (MUST-14, MUST-15).
* Window scaling (RFC 7323 §2.2, §2.3): "both sides MUST send Window Scale
  options in their <SYN> segments to enable window scaling"; then
  Snd.Wind.Shift is the peer's S, used as at most 14, and Rcv.Wind.Shift is
  R, the shift.cnt this side sent; "otherwise, it MUST set both
  Snd.Wind.Shift and Rcv.Wind.Shift to zero".
* Snd.TS.OK (RFC 7323 §3.2): set exactly when TSopt was negotiated, "that is
  both <SYN> and <SYN,ACK> contain TSopt".

A side may send its SYN more than once, and with crossing SYNs each side sends
two SYN segments, so the SYN "of" a side is not always one segment. Where the
SYN segments of one side disagree about an option, the RFC leaves open which
one the other side acted on, and both outcomes are allowed. Where they agree,
the outcome is fixed. -/
def AgreedOk (v : IpVersion) (r : Nat) (tr : List Event) (a : Agreed) : Prop :=
  (∀ ps, peerSyn tr = some ps → SendMss v ps.seg a.sendMss) ∧
  (handshakeSeen tr = true →
    let theirs := peerSyns tr
    let ours := ourSyns tr
    (((a.rcvShift = 0 ∧ a.sndShift = 0) ∧
        (theirs.any (·.wsValues.isEmpty) = true ∨ ours.any (·.wsValues.isEmpty) = true)) ∨
      (a.rcvShift = r ∧ (∃ ps ∈ theirs, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc) ∧
        ours.any (fun o => !o.wsValues.isEmpty) = true)) ∧
    ((a.tsOk = false ∧
        (theirs.any (·.tsValues.isEmpty) = true ∨ ours.any (·.tsValues.isEmpty) = true)) ∨
      (a.tsOk = true ∧ theirs.any (fun o => !o.tsValues.isEmpty) = true ∧
        ours.any (fun o => !o.tsValues.isEmpty) = true)))

/-- Rcv.Wind.Shift in force after `tr`. -/
def rcvShiftNow (a : Agreed) (tr : List Event) : Nat := if handshakeSeen tr then a.rcvShift else 0

/-- Snd.Wind.Shift in force after `tr`. -/
def sndShiftNow (a : Agreed) (tr : List Event) : Nat := if handshakeSeen tr then a.sndShift else 0

/-- Snd.TS.OK after `tr`. -/
def tsOkNow (a : Agreed) (tr : List Event) : Bool := handshakeSeen tr && a.tsOk

/-- SendMSS after `tr`: the agreed one once the peer's SYN segment has
arrived, the default before (MUST-15). -/
def sendMssNow (v : IpVersion) (a : Agreed) (tr : List Event) : Nat :=
  if (peerSyn tr).isSome then a.sendMss else defaultSendMss v

/-! ## What this side fixes -/

/-- What this side fixes for the connection, and the choices the RFC leaves
it. -/
structure LocalConfig where
  /-- MMS_R: the largest transport message it can receive (§3.7.1). -/
  mmsR : Nat
  /-- R: the shift it would like for its receive window (RFC 7323 §2.3). -/
  rcvShiftWanted : Nat
  /-- Its timestamp clock (RFC 7323 §5.4). -/
  clock : TsClock
  /-- Its ISN clock (MUST-8, `IsnClockOk`): the counter value at time `t`
  (ms), taken modulo 2^32. -/
  isnClock : Nat → Nat
  /-- The ISN offset for a connection, a function of its addresses and ports
  (local port, remote port), the F() of §3.4.1; any function is allowed,
  since SHLD-1 is a SHOULD. -/
  isnOffset : Network → UInt16 → UInt16 → Nat
  /-- It implements the RFC 5961 RST mitigation (§3.10.7.4 second check). -/
  rfc5961Rst : Bool
  /-- It implements the RFC 5961 SYN mitigation (§3.10.7.4 fourth check). -/
  rfc5961Syn : Bool
  /-- It implements the RFC 5961 ACK check (MAY-12, §3.10.7.4 fifth check). -/
  rfc5961Ack : Bool
  /-- MAX.SND.WND hard-coded "to a maximum permissible window value" in place
  of the largest window received (§3.10.7.4 fifth check). -/
  maxSndWndCap : Option Nat

/-- MUST-8: "a 32-bit counter" that "monotonically increases until it
wraps": the counter, before it is taken modulo 2^32, increases over every
interval. -/
def IsnClockOk (clk : Nat → Nat) : Prop := ∀ t₁ t₂, t₁ < t₂ → clk t₁ < clk t₂

/-! ## Values computed from the log -/

/-- (ACK field, window in octets) of every <ACK> this side sent: the window
field shifted by the Rcv.Wind.Shift in force, unscaled in a SYN segment
(RFC 7323 §2.2, §2.3). An <RST> is not an <ACK> here. -/
def sentAcks (a : Agreed) (tr : List Event) : List (UInt32 × Nat) :=
  (withPrefix tr).filterMap fun pe =>
    match pe.2 with
    | .sent t =>
      if t.seg.header.flags.ack && !t.seg.header.flags.rst then
        some (t.seg.header.ack,
          if t.seg.isSyn then t.seg.header.window.toNat
          else t.seg.header.window.toNat * 2 ^ rcvShiftNow a pe.1)
      else none
    | _ => none

/-- Last.ACK.sent: "the ACK field from the last segment sent" (RFC 7323 §4.3
rule 1), if one carried ACK. -/
def lastAckSentIn (tr : List Event) : Option UInt32 :=
  ((txs tr).filter (·.seg.header.flags.ack)).getLast?.map (·.seg.header.ack)

/-- The RCV.NXT last announced: the ACK field of the last non-<RST> segment
sent with ACK (an <RST> reply's ACK field is SEG.SEQ+SEG.LEN of the segment
it answers, `RstFormOk`, not RCV.NXT). -/
def lastRcvNxtSent (tr : List Event) : Option UInt32 :=
  ((txs tr).filter fun t => t.seg.header.flags.ack && !t.seg.header.flags.rst).getLast?.map
    (·.seg.header.ack)

/-- The send variables: ISS, SND.NXT, SND.UNA, SND.WND with SND.WL1 and
SND.WL2 (once set), and MAX.SND.WND (§3.3.1, §3.10.7.4). -/
structure SndState where
  iss : Option UInt32
  nxt : UInt32
  una : UInt32
  /-- (SND.WL1, SND.WL2, SND.WND in octets). -/
  wnd : Option (UInt32 × UInt32 × Nat)
  maxWnd : Nat
deriving DecidableEq, Repr

def SndState.init : SndState := { iss := none, nxt := 0, una := 0, wnd := none, maxWnd := 0 }

/-- One log entry's effect on the send variables.

* A sent segment other than an <RST>: the first SYN fixes ISS, with
  SND.UNA = ISS and SND.NXT just past it (§3.10.7.2, §3.10.7.3, §3.10.4);
  after that SND.NXT is just past the furthest sequence number sent.
* A processed segment with ACK (§3.10.7.3 fourth check, §3.10.7.4 fifth
  check): "If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <- SEG.ACK";
  the window is taken when SND.UNA =< SEG.ACK =< SND.NXT and, once a window
  is set, "SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK)",
  scaled by Snd.Wind.Shift (RFC 7323 §2.3). MAX.SND.WND is "the largest
  window that the local sender has ever received from its peer (subject to
  window scaling)". -/
def sndStep (a : Agreed) (st : SndState) (pe : List Event × Event) : SndState :=
  match pe.2 with
  | .sent t =>
    if t.seg.header.flags.rst then st
    else
      let e := t.seg.header.seq + UInt32.ofNat t.seg.segLen
      match st.iss with
      | none =>
        if t.seg.isSyn then { st with iss := some t.seg.header.seq, nxt := e, una := t.seg.header.seq }
        else st
      | some _ => { st with nxt := if lt32 st.nxt e then e else st.nxt }
  | .received r =>
    if r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome then
      let ak := r.seg.header.ack
      let w := peerWindow r.seg (sndShiftNow a pe.1)
      let newer : Bool := match st.wnd with
        | none => true
        | some (wl1, wl2, _) => lt32 wl1 r.seg.header.seq || (wl1 == r.seg.header.seq && le32 wl2 ak)
      { st with
        una := if lt32 st.una ak && le32 ak st.nxt then ak else st.una
        wnd := if le32 st.una ak && le32 ak st.nxt && newer then some (r.seg.header.seq, ak, w) else st.wnd
        maxWnd := max st.maxWnd w }
    else st
  | _ => st

/-- The send variables after the log. -/
def sndState (a : Agreed) (tr : List Event) : SndState :=
  (withPrefix tr).foldl (sndStep a) SndState.init

/-- SND.WL2 and SND.WND: the base and size of the peer's window (RFC 7323
§2.4 rules 3 and 5, "the window announced by the most recent <ACK>", with
the update rule of §3.10.7.4). -/
def peerAckWindow (a : Agreed) (tr : List Event) : Option (UInt32 × Nat) :=
  (sndState a tr).wnd.map fun w => (w.2.1, w.2.2)

/-- The connection is established: the peer's SYN segment was processed and
"SND.UNA > ISS (our SYN has been ACKed)" (§3.10.7.3, §3.10.7.4). -/
def established (a : Agreed) (tr : List Event) : Bool :=
  (peerSyn tr).isSome &&
  match (sndState a tr).iss with
  | some i => lt32 i (sndState a tr).una
  | none => false

/-- Where the connection stands, for the rules of §3.10.7. -/
inductive Phase where
  /-- Nothing sent or processed yet: LISTEN, or before an active OPEN. -/
  | start
  /-- SYN-SENT: this side sent an initial <SYN>; no SYN of the peer
  processed. -/
  | synSent
  /-- SYN-RECEIVED: the peer's SYN processed; this side's SYN not yet
  acknowledged. -/
  | synReceived
  /-- ESTABLISHED and the states after it. -/
  | synchronized
deriving DecidableEq, Repr

def phase (a : Agreed) (tr : List Event) : Phase :=
  if established a tr then .synchronized
  else if (peerSyn tr).isSome then .synReceived
  else if (ourSyns tr).isEmpty then .start
  else .synSent

/-- The states §3.10.7.4 covers ("Other States"). -/
def synced (a : Agreed) (tr : List Event) : Bool :=
  match phase a tr with
  | .synReceived | .synchronized => true
  | _ => false

/-- The sequence number a FIN occupies: the last of the segment. -/
def finSeqOf (s : Segment) : UInt32 := s.header.seq + UInt32.ofNat (s.segLen - 1)

/-- The sequence number of this side's FIN, once sent. -/
def ourFinSeq (tr : List Event) : Option UInt32 :=
  ((txs tr).find? fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst).map (finSeqOf ·.seg)

/-- The sequence number of the peer's FIN, once a segment carrying it was
taken. -/
def peerFinSeq (tr : List Event) : Option UInt32 :=
  ((rxs tr).find? fun r => r.seg.header.flags.fin && r.taken).map (finSeqOf ·.seg)

/-- A sent segment acknowledges the FIN at `fs`. -/
def acksFin (fs : UInt32) (t : Tx) : Bool :=
  t.seg.header.flags.ack && !t.seg.header.flags.rst && lt32 fs t.seg.header.ack

/-- The peer's FIN was taken and acknowledged ("advance RCV.NXT over the FIN,
and send an acknowledgment for the FIN", §3.10.7.4 eighth check). -/
def peerFinDone (tr : List Event) : Bool :=
  match peerFinSeq tr with
  | some fs => (txs tr).any (acksFin fs)
  | none => false

/-- This side's FIN is acknowledged (SND.UNA past it). -/
def ourFinAcked (a : Agreed) (tr : List Event) : Bool :=
  match ourFinSeq tr with
  | some fs => lt32 fs (sndState a tr).una
  | none => false

/-- This side closed first: its FIN was sent before it acknowledged the
peer's FIN (FIN-WAIT-1, FIN-WAIT-2, CLOSING, TIME-WAIT), rather than from
CLOSE-WAIT (LAST-ACK). -/
def activeClose (tr : List Event) : Bool :=
  match (withPrefix tr).find? (fun pe =>
      match pe.2, peerFinSeq pe.1 with
      | .sent t, some fs => acksFin fs t
      | _, _ => false) with
  | some pe => (ourFinSeq pe.1).isSome
  | none => (ourFinSeq tr).isSome

/-- TIME-WAIT: closed first, this side's FIN acknowledged, the peer's FIN
taken (§3.10.7.4 fifth and eighth checks). -/
def timeWait (a : Agreed) (tr : List Event) : Bool :=
  activeClose tr && ourFinAcked a tr && peerFinDone tr

/-- CLOSING: closed first, the peer's FIN taken, this side's FIN not yet
acknowledged. -/
def closing (a : Agreed) (tr : List Event) : Bool :=
  activeClose tr && peerFinDone tr && !ourFinAcked a tr

/-- LAST-ACK: the peer's FIN taken first, then this side's FIN sent. -/
def lastAck (tr : List Event) : Bool :=
  !activeClose tr && (ourFinSeq tr).isSome && peerFinDone tr

/-- When the time-wait timer was last started: on entering TIME-WAIT, and
again on each arriving FIN ("Restart the 2 MSL time-wait timeout",
§3.10.7.4 eighth check). -/
def twAnchor (a : Agreed) (tr : List Event) : Nat :=
  (withPrefix tr).foldl (fun acc pe =>
    if timeWait a (pe.1 ++ [pe.2]) then
      if !timeWait a pe.1 then pe.2.time
      else
        match pe.2 with
        | .received r => if r.seg.header.flags.fin then r.t else acc
        | _ => acc
    else acc) 0

/-- Octet `y` was carried as data by an earlier sent segment. -/
def sentBefore (tr : List Event) (y : UInt32) : Bool :=
  (txs tr).any fun t => inRange32 t.seg.firstDataSeq t.seg.data.length y

/-- How many earlier sent segments carried octet `y`. -/
def sendCount (tr : List Event) (y : UInt32) : Nat :=
  ((txs tr).filter fun t => inRange32 t.seg.firstDataSeq t.seg.data.length y).length

/-- Octet `y` was within the window of the most recent <ACK> when it was
first sent (RFC 7323 §2.4 rule 4, "the original segment was in window when
it was sent"). -/
def OrigInWindow (a : Agreed) (tr : List Event) (y : UInt32) : Prop :=
  match (withPrefix tr).find? (fun pe =>
      match pe.2 with
      | .sent t => inRange32 t.seg.firstDataSeq t.seg.data.length y
      | _ => false) with
  | some pe =>
    match peerAckWindow a pe.1 with
    | some (ak, w) => (y - ak).toNat < w
    | none => False
  | none => False

/-- The segment carries at least one octet of data never sent before. -/
def newData (tr : List Event) (s : Segment) : Bool :=
  (List.range s.data.length).any fun i => !sentBefore tr (s.firstDataSeq + UInt32.ofNat i)

/-- A window probe (RFC 9293 §3.8.6.1, RFC 3168 §6.1.6): data sent while the
peer's window is zero. -/
def isProbe (a : Agreed) (tr : List Event) (s : Segment) : Bool :=
  !s.data.isEmpty &&
  match peerAckWindow a tr with
  | some (_, w) => w == 0
  | none => false

/-- Octet `y` arrived as data in a segment the receiver took. -/
def receivedOctet (tr : List Event) (y : UInt32) : Bool :=
  (rxs tr).any fun r => r.taken && inRange32 r.seg.firstDataSeq r.seg.data.length y

/-- Sequence number `y` (SYN, data or FIN) was occupied by a segment the
receiver took. -/
def coveredRx (tr : List Event) (y : UInt32) : Bool :=
  (rxs tr).any fun r => r.taken && inRange32 r.seg.header.seq r.seg.segLen y

/-- RCV.NXT is one the log allows: never behind the RCV.NXT this side last
announced (each non-<RST> ACK carried RCV.NXT, which only grows), and every
sequence number from the peer's ISN+1 up to it was occupied by a taken
segment. -/
def RcvNxtOk (tr : List Event) (n : UInt32) : Prop :=
  match peerSyn tr with
  | none => True
  | some ps =>
    (∀ la, lastRcvNxtSent tr = some la → le32 la n = true) ∧
    ∀ y, inRange32 (ps.seg.header.seq + 1) (n - (ps.seg.header.seq + 1)).toNat y = true →
      coveredRx tr y = true

/-- The segment that triggered the next ACK, for the SACK rules: the newest
segment received, when the receiver took it. It advanced the Acknowledgment
Number when its data held RCV.NXT. -/
def sackTrigger (tr : List Event) : Option AckTrigger :=
  match (rxs tr).getLast? with
  | some r =>
    if r.taken then
      some { firstSeq := r.seg.firstDataSeq, len := r.seg.data.length,
             advancedAck := inRange32 r.seg.firstDataSeq r.seg.data.length r.d.rcvNxt }
    else none
  | none => none

/-- The TSvals of the last segment received (for an <RST> sent in reply,
RFC 7323 §5.2). -/
def lastRxTsVals (tr : List Event) : List UInt32 :=
  match (rxs tr).getLast? with
  | some r => r.seg.tsValues.map (·.1)
  | none => []

/-! ### The timestamp state over the log -/

/-- TS.Recent at the end of the handshake (RFC 7323 §5.2: "TSval timestamps
sent on <SYN> and <SYN,ACK> segments are used to initialize PAWS"; Appendix
D: on the peer's <SYN> or <SYN,ACK> "save SEG.TSval in the variable
TS.Recent", and "Last.ACK.sent is set to RCV.NXT", which is SEG.SEQ+1). -/
def tsInitFrom (x : Rx) : Option TsConn :=
  x.d.tsVal.map fun v =>
    { st := { tsRecent := v, tsRecentValid := true, lastAckSent := x.seg.header.seq + 1 },
      lastSegmentMs := x.t, lastRecordMs := x.t }

/-- What an arriving segment does to the timestamp state `c` after the log
`p`, and the verdict.

* Before the peer's SYN segment: that SYN segment, when processed,
  initializes TS.Recent and is accepted; anything else is not in window (the
  rules of RFC 9293 §3.10.7.2 and §3.10.7.3, `ActionOk`, handle it).
* On a connection that negotiated TSopt: invalidation if chosen (§5.5), then
  PAWS (§5.3, rules R1-R3), and the time of the last recording for the
  24-day rule.
* Otherwise (TSopt not negotiated, so TSopts are ignored, §3.2): the
  acceptability verdict; a handshake SYN may still initialize TS.Recent. -/
def rxEffect (a : Agreed) (c : Option TsConn) (p : List Event) (x : Rx) :
    PawsVerdict × Option TsConn :=
  let tick (c : TsConn) : TsConn := { c with lastSegmentMs := x.t }
  let byWindow : PawsVerdict := if x.d.inWindow then .accept else .outsideWindow
  if (peerSyn p).isNone then
    if x.seg.isSyn && x.d.action == .process then (.accept, tsInitFrom x)
    else (.outsideWindow, c.map tick)
  else
    match c with
    | none => (byWindow, if x.seg.isSyn then tsInitFrom x else none)
    | some c =>
      if tsOkNow a p then
        let st1 := if x.d.invalidate then { c.st with tsRecentValid := false } else c.st
        ((paws st1 x.seg x.d.tsVal x.d.inWindow).1,
         some { st := (paws st1 x.seg x.d.tsVal x.d.inWindow).2,
                lastSegmentMs := x.t,
                lastRecordMs :=
                  if pawsRecords st1 x.seg x.d.tsVal x.d.inWindow then x.t else c.lastRecordMs })
      else (byWindow, some (tick c))

/-- A sent segment updates Last.ACK.sent when it carries ACK (RFC 7323 §4.3
rule 1) and the time of the last segment. -/
def tsAfterSend (c : TsConn) (x : Tx) : TsConn :=
  { c with st := if x.seg.header.flags.ack then { c.st with lastAckSent := x.seg.header.ack } else c.st,
           lastSegmentMs := x.t }

def tsStep (a : Agreed) (c : Option TsConn) (pe : List Event × Event) : Option TsConn :=
  match pe.2 with
  | .sent x => c.map fun c => tsAfterSend c x
  | .received x => (rxEffect a c pe.1 x).2
  | _ => c

/-- The timestamp state after the log: TS.Recent is set only from TSvals of
segments that actually arrived, by the handshake and by R3. -/
def tsState (a : Agreed) (tr : List Event) : Option TsConn :=
  (withPrefix tr).foldl (tsStep a) none

/-- The invalidation choice (RFC 7323 §5.5), bounded on both sides:

* it MUST happen when the connection has been idle (no segment sent or
  received) for more than 24 days ("require that an implementation of PAWS
  include a mechanism to 'invalidate' the TS.Recent value when a connection
  is idle for more than 24 days");
* it may happen only when TS.Recent has not been recorded for more than 24
  days (§5.5 leaves the idle clock to the implementation, with "update a
  clock ... whenever TS.Recent is updated" as its example; invalidation is
  sanctioned only for an outdated TS.Recent).

Without PAWS running there is nothing to invalidate. -/
def InvalidateOk (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  match tsState a p with
  | some c =>
    if tsOkNow a p then
      (tsIdleLimitMs < x.t - c.lastSegmentMs → x.d.invalidate = true) ∧
      (x.d.invalidate = true → tsIdleLimitMs < x.t - c.lastRecordMs)
    else x.d.invalidate = false
  | none => x.d.invalidate = false

/-- A non-<RST> segment without a Timestamps option on a synchronized
connection with Snd.TS.OK: RFC 7323 §3.2 "If a non-<RST> segment is received
without a TSopt, a TCP SHOULD silently drop the segment". -/
def missingTs (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  synced a p && tsOkNow a p && !x.seg.header.flags.rst && x.seg.tsValues.isEmpty

/-! ### The ECN state over the log -/

/-- ECN-Echo is on (RFC 3168 §6.1.3): a CE mark taken as congestion turns it
on, and "continues to set the ECN-Echo flag in all the ACK packets it sends
... until it receives a CWR packet"; a CE mark on the CWR packet itself keeps
it on ("acknowledgments for subsequent non-CE data packets do not have the
ECN-Echo flag set"). -/
def eceOn (tr : List Event) : Bool :=
  (rxs tr).foldl (fun on r =>
    if r.d.ceHonored then true
    else if r.seg.header.flags.cwr && r.d.action == .process then false
    else on) false

/-- RFC 3168 §6.1.1: "If a host has sent at least one ECN-setup SYN or
ECN-setup SYN-ACK packet, and has received no non-ECN-setup SYN or
non-ECN-setup SYN-ACK packet, then if that host receives TCP data packets
with ECT and CE codepoints set in the IP header, then that host MUST process
these packets as specified for an ECN-capable connection." -/
def ecnRequired (tr : List Event) : Bool :=
  (txs tr).any (·.seg.isEcnSetup) && !(rxs tr).any (·.seg.isNonEcnSetup)

/-- RFC 3168 §6.1.1: "A host MUST NOT set ECT on data packets unless it has
sent at least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has received
at least one ECN-setup SYN or ECN-setup SYN-ACK packet, and has sent no
non-ECN-setup SYN or non-ECN-setup SYN-ACK packet." -/
def ecnMayMark (tr : List Event) : Bool :=
  (txs tr).any (·.seg.isEcnSetup) && (rxs tr).any (·.seg.isEcnSetup) &&
  !(txs tr).any (·.seg.isNonEcnSetup)

/-- ECT was set on an earlier sent segment. -/
def ectEver (tr : List Event) : Bool := (txs tr).any (·.ect)

/-- A congestion window reduction has not yet been followed by a new data
segment (not a window probe), so the next one must carry CWR (RFC 3168
§6.1.2: "the TCP sender sets the CWR flag in the TCP header of the first new
data packet sent after the window reduction"). -/
def cwrPending (a : Agreed) (tr : List Event) : Bool :=
  (withPrefix tr).foldl (fun pend pe =>
    match pe.2 with
    | .cwndReduced _ => true
    | .sent t =>
      if !t.seg.header.flags.syn && newData pe.1 t.seg && !isProbe a pe.1 t.seg then false else pend
    | _ => pend) false

/-! ## Receiving rules -/

/-- The actions §3.10.7.4 allows, in SYN-RECEIVED and the synchronized
states, for a segment that passed the sequence number check (or that the
RCV.WND = 0 allowance lets through), from the second check on.

* Second check, RST. With the RFC 5961 mitigation: "If the RST bit is set
  and the sequence number exactly matches the next expected sequence number
  (RCV.NXT), then TCP endpoints MUST reset the connection"; otherwise "MUST
  send an acknowledgment (challenge ACK) ... MUST drop the unacceptable
  segment". Without it, the connection is reset. In SYN-RECEIVED after a
  passive OPEN the reset returns it to LISTEN.
* Fourth check, SYN. SYN-RECEIVED after a passive OPEN: "return this
  connection to the LISTEN state". Otherwise, with RFC 5961: the challenge
  ACK and a drop; without: "If the SYN is in the window it is an error: send
  a reset, ... enter the CLOSED state".
* Fifth check, ACK. "if the ACK bit is off, drop the segment and return".
  With the RFC 5961 ACK check: "All incoming segments whose ACK value doesn't
  satisfy the above condition [(SND.UNA - MAX.SND.WND) =< SEG.ACK =<
  SND.NXT] MUST be discarded and an ACK sent back". SYN-RECEIVED: "If SND.UNA
  < SEG.ACK =< SND.NXT, then enter ESTABLISHED state", else "form a reset
  segment <SEQ=SEG.ACK><CTL=RST> and send it". Synchronized: "If the ACK acks
  something not yet sent (SEG.ACK > SND.NXT), then send an ACK, drop the
  segment, and return"; otherwise the segment goes on (a duplicate ACK "can
  be ignored"). -/
def SyncedActionOk (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (act : RxAction) : Prop :=
  let s := x.seg
  let f := s.header.flags
  let st := sndState a p
  let passiveRcvd : Bool := phase a p == .synReceived && passiveOpen p
  if f.rst = true then
    if cfg.rfc5961Rst = true ∧ s.header.seq ≠ x.d.rcvNxt then act = .replyAck
    else act = (if passiveRcvd then RxAction.toListen else RxAction.reset)
  else if f.syn = true then
    if passiveRcvd = true then act = .toListen
    else if cfg.rfc5961Syn = true then act = .replyAck
    else act = .rstClose
  else if f.ack = false then act = .dropSilent
  else
    let ak := s.header.ack
    let m := cfg.maxSndWndCap.getD st.maxWnd
    if cfg.rfc5961Ack = true ∧
        ¬(le32 (st.una - UInt32.ofNat m) ak = true ∧ le32 ak st.nxt = true) then
      act = .replyAck
    else if phase a p = .synReceived then
      if lt32 st.una ak = true ∧ le32 ak st.nxt = true then act = .process else act = .replyRst
    else if lt32 st.nxt ak = true then act = .replyAck
    else act = .process

/-- The action taken on an arriving segment is allowed.

* LISTEN, the start of a passive log (§3.10.7.2): the log starts with a
  <SYN> without ACK or RST, which is processed. (Other segments arriving in
  LISTEN start no connection, `ListenOk`.)
* SYN-SENT (§3.10.7.3): "If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset
  (unless the RST bit is set, if so drop the segment and return)"; an <RST>
  with an acceptable ACK resets the connection ("Otherwise (no ACK), drop
  the segment"), and a stack with the RFC 5961 mitigation may first check
  SEG.SEQ against RCV.NXT, which SYN-SENT does not yet know, so it may drop
  instead; a SYN is processed; "if neither of the SYN or RST bits is set,
  then drop the segment".
* SYN-RECEIVED and the synchronized states (§3.10.7.4): PAWS R1 rejects with
  an ACK (RFC 7323 §5.3); a segment missing its TSopt may be dropped
  silently (RFC 7323 §3.2); "If an incoming segment is not acceptable, an
  acknowledgment should be sent in reply (unless the RST bit is set, if so
  drop the segment and return)"; with RCV.WND = 0 the "special allowance
  ... to accept valid ACKs, URGs, and RSTs" lets a non-SYN segment through
  to the later checks with its data dropped; a segment that passed goes
  through `SyncedActionOk`. In TIME-WAIT a new <SYN> may reopen the
  connection (MAY-2).

A segment is never the cause of an abort except as these rules say: in
particular a missing TSopt never is (RFC 7323 §3.2, "A TCP MUST NOT abort a
TCP connection because any segment lacks an expected TSopt"). -/
def ActionOk (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  let s := x.seg
  let f := s.header.flags
  let st := sndState a p
  match phase a p with
  | .start => s.isInitialSyn = true ∧ f.rst = false ∧ x.d.action = .process
  | .synSent =>
    let ak := s.header.ack
    if f.ack = true ∧ (le32 ak (st.iss.getD 0) = true ∨ lt32 st.nxt ak = true) then
      x.d.action = (if f.rst then RxAction.dropSilent else RxAction.replyRst)
    else if f.rst = true then
      if f.ack = true then
        x.d.action = .reset ∨ (cfg.rfc5961Rst = true ∧ x.d.action = .dropSilent)
      else x.d.action = .dropSilent
    else if f.syn = true then x.d.action = .process
    else x.d.action = .dropSilent
  | .synReceived | .synchronized =>
    (timeWait a p = true ∧ s.isInitialSyn = true ∧ f.rst = false ∧ x.d.action = .reopen) ∨
    (if x.d.verdict = .rejectSendAck then x.d.action = .replyAck
     else if x.d.verdict = .dropMissingTs then x.d.action = .dropSilent
     else if x.d.inWindow = true then SyncedActionOk cfg a p x x.d.action
     else
       x.d.action = (if f.rst then RxAction.dropSilent else RxAction.replyAck) ∨
       (x.d.rcvWnd = 0 ∧ f.syn = false ∧ SyncedActionOk cfg a p x x.d.action))

/-- The reply an arriving segment owes, if any: the ACK or reset its action
names, and on processing a SYN the <SYN,ACK> (§3.10.7.2, §3.10.7.3 "enter
SYN-RECEIVED, form a SYN,ACK segment ... and send it") or, when it
acknowledges this side's SYN, the ACK of §3.10.7.3 ("form an ACK segment
<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK> and send it"), which "Some TCP
implementations suppress ... when the received segment contains data that
will anyways generate an acknowledgment", so it is owed only for a segment
with neither data nor FIN. -/
def demandedReply (a : Agreed) (p : List Event) (x : Rx) : Option Reply :=
  match x.d.action with
  | .replyAck => some (.ack x.d.rcvNxt)
  | .replyRst | .rstClose => some (.rst x.seg)
  | .process =>
    match phase a p with
    | .start => some .synAck
    | .synSent =>
      if x.seg.header.flags.ack then
        if x.seg.data.isEmpty && !x.seg.header.flags.fin then some .ackData else none
      else some .synAck
    | _ => none
  | _ => none

/-- One entry's effect on the owed replies. A sent segment discharges the
first one; an ACK also discharges every other owed ACK, since one ACK
answers them all (MUST-58, MUST-59: "it MUST process them all before sending
any ACK segments"). -/
def owedStep (a : Agreed) (o : List Reply) (pe : List Event × Event) : List Reply :=
  match pe.2 with
  | .received x =>
    match demandedReply a pe.1 x with
    | some r => o ++ [r]
    | none => o
  | .sent _ =>
    match o with
    | [] => []
    | r :: rest => if r.isAck then rest.filter (fun q => !q.isAck) else rest
  | .closed _ _ => []
  | .cwndReduced _ => o

/-- The replies owed after the log, oldest first. -/
def owedReplies (a : Agreed) (tr : List Event) : List Reply :=
  (withPrefix tr).foldl (owedStep a) []

/-- A sent segment is the reply `r` after the log `p`, with every field the
RFC fixes. -/
def ReplyOk (a : Agreed) (p : List Event) (s : Segment) : Reply → Prop
  | .ack rcvNxt =>
    s.header.flags.ack = true ∧ s.header.flags.syn = false ∧ s.header.flags.rst = false ∧
    s.header.flags.fin = false ∧ s.header.flags.urg = false ∧ s.header.flags.psh = false ∧
    s.data = [] ∧ s.header.seq = (sndState a p).nxt ∧
    le32 rcvNxt s.header.ack = true ∧ RcvNxtOk p s.header.ack
  | .ackData =>
    s.header.flags.ack = true ∧ s.header.flags.syn = false ∧ s.header.flags.rst = false ∧
    s.header.seq = (sndState a p).nxt ∧ RcvNxtOk p s.header.ack
  | .synAck =>
    s.header.flags.syn = true ∧ s.header.flags.ack = true ∧ s.header.flags.rst = false ∧
    s.header.flags.fin = false
  | .rst o => RstFormOk o s

/-- The last segment sent or received. -/
def lastRxTx (tr : List Event) : Option Event :=
  (tr.filter fun e => match e with
    | .sent _ | .received _ => true
    | _ => false).getLast?

/-- The last segment received owes the reset of `rstClose`, not yet sent. -/
def awaitingRstClose (tr : List Event) : Bool :=
  match lastRxTx tr with
  | some (.received r) => r.d.action == .rstClose
  | _ => false

/-- The connection is over: deleted (`Event.closed`), reset by the peer,
returned to LISTEN, reopened as a new connection, or closed after the reset
of `rstClose` went out. -/
def ended (tr : List Event) : Bool :=
  (withPrefix tr).any fun pe =>
    match pe.2 with
    | .closed _ _ => true
    | .received r => r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen
    | .sent _ => awaitingRstClose pe.1
    | .cwndReduced _ => false

/-- This side may reset the connection itself, with
`<SEQ=SND.NXT><CTL=RST>`: in SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2 and CLOSE-WAIT (§3.10.5 ABORT); in CLOSING, LAST-ACK and
TIME-WAIT ABORT deletes the connection without a reset. -/
def abortMayRst (a : Agreed) (p : List Event) : Bool :=
  synced a p && !closing a p && !lastAck p && !timeWait a p

/-- The last entry is an <RST> this side sent of its own accord, not as an
owed reply, so the connection must now be deleted (§3.10.5). -/
def pendingAbort (a : Agreed) (p : List Event) : Bool :=
  match p.getLast? with
  | some (.sent t) =>
    t.seg.header.flags.rst &&
    !(match owedReplies a p.dropLast with
      | .rst _ :: _ => true
      | _ => false)
  | _ => false

/-- The decision on an arriving segment `x` after the log `p` is allowed.

* The octets decode as the segment (`Received`).
* The TSval used: for a handshake SYN, one of its TSvals or none if it has
  none (Appendix D, RFC 7323 §4.3); otherwise `PawsTsInput` with Snd.TS.OK.
* The verdict follows `rxEffect`, or is the silent drop of a segment
  missing its TSopt (RFC 7323 §3.2); invalidation meets `InvalidateOk`.
* The action meets `ActionOk`.
* In SYN-RECEIVED and the synchronized states: the window verdict meets
  `InWindowOk` against RCV.NXT, RCV.WND and every <ACK> this side sent
  (RFC 7323 §2.4 rule 1, RFC 9293 Table 6); RCV.NXT is one the log allows
  (`RcvNxtOk`); RCV.WND is one the window field can announce (RFC 7323
  §2.3, SEG.WND = RCV.WND >> Rcv.Wind.Shift in 16 bits). Before them a
  segment is in window exactly when it is a SYN.
* ECN (RFC 3168 §6.1.1, §6.1.3, §6.1.5): a CE mark can be honored only if
  present; on an accepted data segment it MUST be honored when
  `ecnRequired`; out of window it may be ignored ("SHOULD ignore the CE
  codepoint on out-of-window packets"). -/
def RecvOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  let sy := synced a p
  Received net x.bytes (.accept x.seg) ∧
  (if isHandshakeSyn p x then OptionChoice (x.seg.tsValues.map (·.1)) x.d.tsVal
   else PawsTsInput (tsOkNow a p) x.seg x.d.tsVal) ∧
  (x.d.verdict = (rxEffect a (tsState a p) p x).1 ∨
    (x.d.verdict = .dropMissingTs ∧ missingTs a p x = true)) ∧
  InvalidateOk a p x ∧
  ActionOk cfg a p x ∧
  (x.d.ceHonored = true → x.ce = true ∧ sy = true) ∧
  (sy = false → x.d.inWindow = x.seg.isSyn) ∧
  (sy = true →
    InWindowOk { rcvNxt := x.d.rcvNxt, rcvWnd := x.d.rcvWnd, sentAcks := sentAcks a p }
      x.seg x.d.inWindow ∧
    RcvNxtOk p x.d.rcvNxt ∧
    x.d.rcvWnd < 65536 * 2 ^ rcvShiftNow a p ∧
    (x.ce = true → x.d.verdict = .accept → x.seg.data ≠ [] → ecnRequired p = true →
      x.d.ceHonored = true))

/-! ## Sending rules -/

/-- The peer's initial <SYN> carried an option: `p` holds for it. -/
def peerInitialSynHas (tr : List Event) (p : Segment → Bool) : Bool :=
  match peerInitialSyn tr with
  | some s => p s
  | none => false

/-- Every data octet of `s` is within the peer's window (RFC 7323 §2.4):

* an initial transmission within the window of the most recent <ACK>
  (rule 3);
* a retransmission without regard to the window if its original was in
  window when it was sent, and it is the first retransmission or out of
  window by less than 2^Rcv.Wind.Shift (rule 4, which names Rcv.Wind.Shift);
* other retransmissions only within that window (rule 5);
* a zero window may always be probed with new data or a retransmission
  (RFC 9293 §3.8.6.1, MUST-36: "at least one octet ... even if the send
  window is zero").

Before a window has been set there is none, and data may go only in a SYN
segment. -/
def DataWindowOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  ∀ i < s.data.length,
    let y := s.firstDataSeq + UInt32.ofNat i
    match peerAckWindow a p with
    | none => s.header.flags.syn = true
    | some (ak, w) =>
      let off := (y - ak).toNat
      off < w ∨ w = 0 ∨
      (sentBefore p y = true ∧ OrigInWindow a p y ∧
        (sendCount p y = 1 ∨ off - w < 2 ^ rcvShiftNow a p))

/-- The rules a generated segment `x` must meet after the log `p`, beyond its
encoding.

* Replies (RFC 9293 §3.5.2, §3.10.7): while a reply is owed, the segment is
  that reply (`ReplyOk`). Otherwise an <RST> is only this side's own reset,
  `<SEQ=SND.NXT><CTL=RST>`, where ABORT sends one (§3.10.5), and the
  connection is then deleted (`EventOk`); "A reset must not be sent if it
  is not clear that this is the case" (§3.5.2).
* SYN segments: every SYN carries ISS; an initial <SYN> only before the
  peer's SYN is processed; a <SYN,ACK> only in SYN-RECEIVED, with ACK =
  IRS+1 = RCV.NXT (§3.10.7.2, §3.10.7.3).
* Other non-<RST> segments only from SYN-RECEIVED on, with ACK set (§3.1,
  §3.10.7.3: "Any other control or data-bearing segment (not containing
  SYN) must have an ACK"), SEG.SEQ not past SND.NXT (§3.3.1: sequence space
  is sent in order), and an ACK field that is RCV.NXT (`RcvNxtOk`).
* MSS only in SYN segments (MUST-65), value at most MMS_R - 20 (MUST-67).
* Window Scale only in a SYN; in a <SYN,ACK> only if the peer's initial
  <SYN> carried one; shift.cnt = R and R ≤ 14 (RFC 7323 §2.2, §2.3).
* Window field: in a SYN segment not scaled (RFC 7323 §2.2), so the offered
  window capped at the largest value the 16-bit field holds; otherwise
  RCV.WND >> Rcv.Wind.Shift (RFC 7323 §2.3), which must fit the field.
* Timestamps in a <SYN,ACK> only if the peer's initial <SYN> carried one, or
  the SYNs crossed and this side's initial <SYN> carried one (RFC 7323 §3.2).
* Once Snd.TS.OK, Timestamps in every non-<RST> segment, SYN segments
  included (RFC 7323 §3.2 "the TSopt MUST be sent in every non-<RST>
  segment for the duration of the connection").
* TSval: the clock's value at the time of sending (§3.2 "the current value of
  the timestamp clock"); an <RST> may instead carry zero (§5.2).
* TSecr with ACK set: TS.Recent as the log leaves it (§3.2 "MUST echo a
  recently received TSval", §4.3 rule 3); an <RST> may instead echo a TSval
  of the segment it answers (§5.2). The one case with no TSval to echo is a
  <SYN,ACK> with crossing SYNs where no handshake SYN of the peer carried
  one, which §3.2 still allows to carry TSopt; its TSecr is then not
  constrained. With ACK clear, TSecr is not constrained (it SHOULD be zero,
  §3.2).
* SACK-Permitted only in a SYN (RFC 2018 §2 "MUST NOT be sent on non-SYN
  segments"); SACK only if the peer's SYN segment carried SACK-Permitted
  (RFC 2018 §4), with blocks per `SackOptionOk`, over a queue that holds only
  octets that arrived.
* URG (§3.8.5): set exactly when urgent data is outstanding, that is SND.UP
  is ahead of SEG.SEQ ("The absence of this flag indicates that there is no
  urgent data outstanding"); then SEG.SEQ + urgent = SND.UP (MUST-62), so
  the pointer is past at least one octet. When SND.UP is 65536 or more
  octets ahead the 16-bit field cannot point to it and the RFCs in scope
  give no encoding, so the field is then not constrained.
* Data within the peer's window (`DataWindowOk`).
* ECN (RFC 3168 §6.1.1-§6.1.6): an ECN-setup <SYN,ACK> only after an
  ECN-setup SYN was received; ECT only on a segment with data (not a SYN
  segment, §6.1.1; not a pure ACK, §6.1.4) that retransmits no octet
  (§6.1.5) and is not a window probe (§6.1.6), and only when `ecnMayMark`;
  never CWR on a window probe (§6.1.6); once ECT has been set on a data
  packet, CWR "correctly set" (§6.1.1), that is on the first new data
  segment after a congestion window reduction (§6.1.2; on other segments it
  SHOULD NOT be set, which is allowed); on non-SYN, non-<RST> <ACK>s, ECE set
  only while ECN-Echo is on, and while it is on always when `ecnRequired`
  (§6.1.3). -/
def SendRules (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  let s := x.seg
  let f := s.header.flags
  let loc := x.loc
  let st := sndState a p
  let probe := isProbe a p s
  (match owedReplies a p with
   | r :: _ => ReplyOk a p s r
   | [] =>
     f.rst = true →
       abortMayRst a p = true ∧ s.header.seq = st.nxt ∧ f.ack = false ∧ f.syn = false) ∧
  (f.syn = true → ∀ i, st.iss = some i → s.header.seq = i) ∧
  (f.syn = true → f.ack = false → phase a p = .start ∨ phase a p = .synSent) ∧
  (f.syn = true → f.ack = true →
      phase a p = .synReceived ∧ ∀ ps, peerSyn p = some ps → s.header.ack = ps.seg.header.seq + 1) ∧
  (f.syn = false → f.rst = false →
      synced a p = true ∧ f.ack = true ∧ le32 s.header.seq st.nxt = true ∧ RcvNxtOk p s.header.ack) ∧
  (∀ v ∈ s.mssValues, f.syn = true ∧ v + 20 ≤ cfg.mmsR) ∧
  (∀ c ∈ s.wsValues,
      f.syn = true ∧ (f.ack = true → peerInitialSynHas p (fun o => !o.wsValues.isEmpty) = true) ∧
      c = cfg.rcvShiftWanted ∧ cfg.rcvShiftWanted ≤ maxShift) ∧
  (if f.syn then s.header.window.toNat = min loc.rcvWnd 65535
   else s.header.window.toNat = loc.rcvWnd / 2 ^ rcvShiftNow a p ∧
        loc.rcvWnd / 2 ^ rcvShiftNow a p < 65536) ∧
  (s.isSynAck = true → s.tsValues ≠ [] →
      peerInitialSynHas p (fun o => !o.tsValues.isEmpty) = true ∨
      (crossingSyns p = true ∧
        (ourSyns p).any (fun o => o.isInitialSyn && !o.tsValues.isEmpty) = true)) ∧
  (tsOkNow a p = true → f.rst = false → s.tsValues ≠ []) ∧
  (∀ q ∈ s.tsValues,
      (q.1 = cfg.clock.value x.t ∨ (f.rst = true ∧ q.1 = 0)) ∧
      (f.ack = true →
        (match tsState a p with
         | some c => q.2 = c.st.tsRecent
         | none => s.isSynAck = true ∧ crossingSyns p = true) ∨
        (f.rst = true ∧ q.2 ∈ lastRxTsVals p))) ∧
  (s.hasSackPermitted = true → f.syn = true) ∧
  (∀ bs ∈ s.sackValues,
      (match peerSyn p with
       | some ps => ps.seg.hasSackPermitted = true
       | none => False) ∧
      SackOptionOk { held := loc.held, trigger := sackTrigger p } s.header.ack bs) ∧
  (∀ y, loc.held y = true → receivedOctet p y = true) ∧
  (f.urg = true ↔ ∃ up, loc.sndUp = some up ∧ lt32 s.header.seq up = true) ∧
  (∀ up, loc.sndUp = some up → lt32 s.header.seq up = true →
      (up - s.header.seq).toNat < 65536 → s.header.urgent.toNat = (up - s.header.seq).toNat) ∧
  DataWindowOk a p s ∧
  (s.isEcnSetupSynAck = true → (rxs p).any (·.seg.isEcnSetupSyn) = true) ∧
  (x.ect = true →
      f.syn = false ∧ s.data ≠ [] ∧
      (∀ i < s.data.length, sentBefore p (s.firstDataSeq + UInt32.ofNat i) = false) ∧
      probe = false ∧ ecnMayMark p = true) ∧
  (f.cwr = true → probe = false) ∧
  (ectEver p = true → cwrPending a p = true → f.syn = false → newData p s = true →
      probe = false → f.cwr = true) ∧
  (f.syn = false → f.ack = true → f.rst = false →
      (f.ece = true → eceOn p = true) ∧
      (ecnRequired p = true → eceOn p = true → f.ece = true))

/-- A sent segment is correct after the log `p`: correctly encoded, within the
sending rules, its data within the effective send MSS (MUST-16), and the
first SYN carrying the ISN the ISN clock gives at that time plus the
connection's offset (MUST-8, §3.4.1 "ISN = M + F(localip, localport,
remoteip, remoteport, secretkey)"). -/
def SendOk (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) : Prop :=
  Encodes net x.seg x.bytes ∧ SendRules cfg a p x ∧
  SegmentSizeOk (sendMssNow net.version a p) x.loc.mmsS x.loc.ipOptionSize x.seg ∧
  (x.seg.header.flags.syn = true → (sndState a p).iss = none →
    x.seg.header.seq =
      UInt32.ofNat (cfg.isnClock x.t + cfg.isnOffset net x.seg.header.srcPort x.seg.header.dstPort))

/-- Deleting the connection is allowed (§3.10.5, §3.10.7.4, §3.10.8).

* ABORT: where it sends `<SEQ=SND.NXT><CTL=RST>`, that reset was the entry
  just before.
* Timeout: not in TIME-WAIT, where nothing is outstanding and only the
  time-wait timer runs.
* LAST-ACK: once this side's FIN is acknowledged.
* TIME-WAIT: "When a connection is closed actively, it MUST linger in the
  TIME-WAIT state for a time 2xMSL" (MUST-13), from the last start of the
  timer. -/
def CloseOk (a : Agreed) (p : List Event) (t : Nat) : CloseCause → Prop
  | .abort => abortMayRst a p = true → pendingAbort a p = true
  | .timeout => timeWait a p = false
  | .finished => lastAck p = true ∧ ourFinAcked a p = true
  | .timeWaitDone => timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ t

/-- One log entry is correct after the entries before it, and the agreed
values are allowed by the log up to it. Nothing follows the end of the
connection; the reset that `rstClose` owes comes right after it; this side's
own reset is followed by deleting the connection. -/
def EventOk (net : Network) (cfg : LocalConfig) (a : Agreed) (pe : List Event × Event) : Prop :=
  AgreedOk net.version cfg.rcvShiftWanted (pe.1 ++ [pe.2]) a ∧
  ended pe.1 = false ∧
  (awaitingRstClose pe.1 = true → ∃ x, pe.2 = .sent x) ∧
  (pendingAbort a pe.1 = true → ∃ t, pe.2 = .closed t .abort) ∧
  match pe.2 with
  | .sent x => SendOk net cfg a pe.1 x
  | .received x => RecvOk net cfg a pe.1 x
  | .cwndReduced _ => True
  | .closed t c => CloseOk a pe.1 t c

/-- Data octets sent by time `t`. -/
def bytesSent (tr : List Event) (t : Nat) : Nat :=
  (((txs tr).filter (·.t ≤ t)).map (·.seg.data.length)).sum

/-- The ACK delay limit: "the delay MUST be less than 0.5 seconds"
(MUST-40, §3.8.6.3), in ms. -/
def ackDelayMs : Nat := 500

/-- An arriving segment that must be acknowledged: taken data or FIN at the
left window edge (§3.10.7.4 seventh step, "Send an acknowledgment"; eighth
step, "send an acknowledgment for the FIN"), or a <SYN,ACK> in SYN-SENT
carrying data or FIN, whose own ACK was suppressed (`demandedReply`). Data on
a SYN in LISTEN waits for ESTABLISHED (§3.10.7.2), so it is not here. -/
def needsAck (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  x.taken && (!x.seg.data.isEmpty || x.seg.header.flags.fin) &&
  match phase a p with
  | .synSent => x.seg.isSynAck
  | .synReceived | .synchronized => !x.seg.header.flags.syn && x.seg.header.seq == x.d.rcvNxt
  | .start => false

/-- A sent segment acknowledges at least the first data octet (or FIN) of
`x`. -/
def acksRx (x : Rx) (t : Tx) : Bool :=
  t.seg.header.flags.ack && !t.seg.header.flags.rst && lt32 x.seg.firstDataSeq t.seg.header.ack

/-- MUST-40 over the log: no entry comes 500 ms or more after a segment that
must be acknowledged unless an ACK for it went out within the 500 ms. -/
def AckDeadlinesOk (a : Agreed) (tr : List Event) : Prop :=
  ∀ i j r, i < j → tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ e, tr[j]? = some e ∧ r.t + ackDelayMs ≤ e.time) →
    ∃ k t, i < k ∧ k < j ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧ acksRx r t = true

/-- A correct log: times in order, a timestamp clock that meets RFC 7323
§4.1 and §5.4 within `tolPpm`, an ISN clock that meets MUST-8, the ACK
deadline, and every entry correct after the ones before it. -/
def ValidTrace (net : Network) (tolPpm : Nat) (cfg : LocalConfig) (a : Agreed)
    (tr : List Event) : Prop :=
  TimesOk tr ∧ TsClockOk cfg.clock tolPpm (bytesSent tr) mslMs ∧ IsnClockOk cfg.isnClock ∧
  AckDeadlinesOk a tr ∧
  ∀ pe ∈ withPrefix tr, EventOk net cfg a pe

/-- A segment fit to send after the log `tr`: the log with it appended is
correct. -/
def ValidOutgoing (net : Network) (tolPpm : Nat) (cfg : LocalConfig) (a : Agreed)
    (tr : List Event) (x : Tx) : Prop :=
  ValidTrace net tolPpm cfg a (tr ++ [.sent x])

/-- A complete log, with nothing left to do: correct, no reply still owed,
no reset of this side's own still waiting for the connection to be deleted,
and every segment that needed an ACK acknowledged within 500 ms or the
connection over within that time. -/
def ValidFinishedTrace (net : Network) (tolPpm : Nat) (cfg : LocalConfig) (a : Agreed)
    (tr : List Event) : Prop :=
  ValidTrace net tolPpm cfg a tr ∧ owedReplies a tr = [] ∧ pendingAbort a tr = false ∧
  ∀ i r, tr[i]? = some (.received r) → needsAck a (tr.take i) r = true →
    (∃ k t, i < k ∧ tr[k]? = some (.sent t) ∧ t.t < r.t + ackDelayMs ∧ acksRx r t = true) ∨
    (∃ k e, i < k ∧ tr[k]? = some e ∧ e.time < r.t + ackDelayMs ∧ ended (tr.take (k + 1)) = true)

/-- MAY-2 condition (1): a connection reopened from TIME-WAIT "assigns its
initial sequence number for the new connection to be larger than the
largest sequence number it used on the previous connection incarnation". -/
def ReopenIsnOk (a : Agreed) (old : List Event) (newIss : UInt32) : Prop :=
  lt32 ((sndState a old).nxt - 1) newIss = true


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
