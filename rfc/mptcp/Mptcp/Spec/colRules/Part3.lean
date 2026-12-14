import Mptcp.Spec.colRules.Part2

section

namespace MptcpSpec

/- RFC 8684 §3.1, verbatim:

   There could be situations where both A and B attempt to transmit
   initial data at the same time.  For example, if A did not initially
   have data to send but then needed to transmit data before it had
   received anything from B, it would use an MP_CAPABLE option with data
   parameters (since it would not know if the MP_CAPABLE on the ACK was
   received).  In such a situation, B may also have transmitted data
   with a DSS option, but it had not yet been received at A.  Therefore,
   B has received data with an MP_CAPABLE mapping after it has sent data
   with a DSS option.  To ensure that these situations can be handled,
   it follows that the data parameters in an MP_CAPABLE are semantically
   equivalent to those in a DSS option and can be used interchangeably.
   Similar situations could occur when the MP_CAPABLE with data is lost
   and retransmitted.  Furthermore, in the case of TCP segmentation
   offloading, the MP_CAPABLE with data parameters may be duplicated
   across multiple packets, and implementations must also be able to
   cope with duplicate MP_CAPABLE mappings as well as duplicate DSS
   mappings.
-/
/- RFC 8684 §3.3.1, verbatim:

   A mapping is fixed, in that the subflow sequence number is bound to
   the data sequence number after the mapping has been processed.  A
   sender MUST NOT change this mapping after it has been declared;
   however, the same data sequence number can be mapped to by different
   subflows for retransmission purposes (see Section 3.3.6).  This would
   also permit the same data to be sent simultaneously on multiple
   subflows for resilience or efficiency purposes, especially in the
   case of lossy links.  Although the detailed specification of such
   operation is outside the scope of this document, an implementation
   SHOULD treat the first data that is received at a subflow for the
   data sequence space as the data that should be delivered to the
   application, and any subsequent data for that sequence space SHOULD
   be ignored.
-/
/- RFC 8684 §3.7, verbatim:

   A special case is when there is a single subflow and it fails with a
   checksum error.  If it is known that all unacknowledged data in
   flight is contiguous (which will usually be the case with a single
   subflow), an infinite mapping can be applied to the subflow without
   the need to close it first, essentially turning off all further MPTCP
   signaling.  In this case, if a receiver identifies a checksum failure
   when there is only one path, it will send back an MP_FAIL option on
   the subflow-level ACK, referring to the data-level sequence number of
   the start of the segment on which the checksum error was detected.
   The sender will receive this information and, if all unacknowledged
   data in flight is contiguous, will signal an infinite mapping.  This
   infinite mapping will be a DSS option (Section 3.3) on the first new
   packet, containing a Data Sequence Mapping that acts retroactively,
   referring to the start of the subflow sequence number of the most
   recent segment that was known to be delivered intact (i.e., was
   successfully DATA_ACKed).  From that point onward, data can be
   altered by a middlebox without affecting MPTCP, as the data stream is
   equivalent to a regular, legacy TCP session.  While in theory paths
   may only be damaged in one direction -- and the MP_FAIL signal
   affects only one direction of traffic -- for simplicity of
   implementation, the receiver of an MP_FAIL MUST also respond with an
   MP_FAIL in the reverse direction and entirely revert to a regular TCP
   session.
-/
/-- §3.3.1: "A mapping is fixed, in that the subflow sequence number is bound
to the data sequence number after the mapping has been processed. A sender
MUST NOT change this mapping after it has been declared". `history` is every
finite mapping the sender has declared on this subflow (DSS or MP_CAPABLE data
parameters, which are "semantically equivalent", §3.1). A new finite mapping
that covers any subflow position an earlier one covers MUST preserve the
DSN of every shared octet. Declaration boundaries may differ. Unwrapped
positions distinguish different traversals of the TCP sequence space.
The same DSN may be
mapped again on a different subflow (§3.3.1), so the rule is per subflow. An
infinite mapping is excluded: §3.7 makes it act "retroactively" over data an
earlier mapping covered (`InfiniteMappingOk` ties its start to the earlier
binding). -/
def MappingUnchanged (history : List Declared) (m : Declared) : Prop :=
  m.wellFormed ∧ (∀ h ∈ history, h.wellFormed) ∧
  (m.dataLevelLength ≠ 0 →
    ∀ h ∈ history, h.dataLevelLength ≠ 0 → ∀ s, h.covers s → m.covers s →
      h.dsn64 + UInt64.ofNat (s - h.subflowOffset) =
        m.dsn64 + UInt64.ofNat (s - m.subflowOffset))

/- RFC 8684 §3.3.1, verbatim:

   An implementation MUST send the full 64-bit data sequence number if
   it is transmitting at a sufficiently high rate that the 32-bit value
   could wrap within the Maximum Segment Lifetime (MSL) [RFC7323].  The
   lengths of the DSNs used in these values (which may be different) are
   declared with flags in the DSS option.  Implementations MUST accept a
   32-bit DSN and implicitly promote it to a 64-bit quantity by
   incrementing the upper 32 bits of the sequence number each time the
   lower 32 bits wrap.  A sanity check MUST be implemented to ensure
   that a wrap occurs at an expected time (e.g., the sequence number
   jumps from a very high number to a very low number) and is not
   triggered by out-of-order packets.
-/
/-- §3.3.1: "Implementations MUST accept a 32-bit DSN and implicitly promote
it to a 64-bit quantity by incrementing the upper 32 bits of the sequence
number each time the lower 32 bits wrap. A sanity check MUST be implemented to
ensure that a wrap occurs at an expected time ... and is not triggered by
out-of-order packets."

The RFC fixes what the check must achieve and leaves the method open, so this
is a relation over the full DSN `d` the sender put in its mapping (the
receiver sees only its low 32 bits) and the value `v` the receiver promotes it
to. `ref` is the receiver's Data ACK (the next DSN it expects) and `rwnd` its
connection-level receive window (§3.3.4); `edge = ref + rwnd` (modulo 2^64) is
the right edge, which never shrinks (§3.3.4), and a sender only sends data
below a right edge it has received (§3.3.5).

* `v` has the received low 32 bits ("implicitly promote it").
* Data in the window is promoted to its true DSN: "a wrap occurs at an
  expected time" (a low half that wrapped past 2^32 inside the window gets
  upper half + 1), and in-window segments that arrive out of order still get
  their own DSN ("not triggered by out-of-order packets").
* Old data, below `ref` but within the last 2^32 values before the right edge
  (a reordered or retransmitted segment the receiver already has), is never
  promoted into the window, so it is never taken for new data. Which value
  outside the window it gets is the implementation's choice: such data is out
  of window and dropped either way (§3.8).
* Data more than 2^32 below the right edge is not distinguishable by 32 bits,
  and the RFC requires the full 64-bit DSN wherever the 32-bit value could wrap
  within the MSL (`WideWhenWrapRisk`), so no requirement is stated for it. -/
def PromoteDsn (ref : UInt64) (rwnd : Nat) (d v : UInt64) : Prop :=
  let edge := (ref.toNat + rwnd) % 2 ^ 64
  let back := (edge + 2 ^ 64 - d.toNat) % 2 ^ 64
  v.toNat % 2 ^ 32 = d.toNat % 2 ^ 32 ∧
  ((d.toNat + 2 ^ 64 - ref.toNat) % 2 ^ 64 < rwnd → v = d) ∧
  (rwnd < back → back ≤ 2 ^ 32 →
    ¬ ((v.toNat + 2 ^ 64 - ref.toNat) % 2 ^ 64 < rwnd))

/- RFC 8684 §3.3.2, verbatim:

   The Data ACK, as for the DSN, can be sent as the full 64-bit value or
   as the lower 32 bits.  If data is received with a 64-bit DSN, it MUST
   be acknowledged with a 64-bit Data ACK.  If the DSN received is
   32 bits, an implementation can choose whether to send a 32-bit or
   64-bit Data ACK, and an implementation MUST accept either in this
   situation.
-/
/-- §3.3.2: a 32-bit Data ACK MUST be accepted (§3.3.2: "an implementation
MUST accept either"), promoted as a DSN is (§3.3.1). A Data ACK can only
acknowledge data already sent, so it is the value with the received low 32
bits among the 2^32 values ending at SND.NXT, inclusive (`sndNxt` is the DSN
of the sender's next new octet). -/
def PromoteDataAck (sndNxt : UInt64) (low : UInt32) (v : UInt64) : Prop :=
  v.toNat % 2 ^ 32 = low.toNat ∧ (sndNxt.toNat + 2 ^ 64 - v.toNat) % 2 ^ 64 < 2 ^ 32

/- RFC 8684 §3.3.2, verbatim:

   The Data ACK, as for the DSN, can be sent as the full 64-bit value or
   as the lower 32 bits.  If data is received with a 64-bit DSN, it MUST
   be acknowledged with a 64-bit Data ACK.  If the DSN received is
   32 bits, an implementation can choose whether to send a 32-bit or
   64-bit Data ACK, and an implementation MUST accept either in this
   situation.
-/
/-- §3.3.2: "If data is received with a 64-bit DSN, it MUST be acknowledged
with a 64-bit Data ACK. If the DSN received is 32 bits, an implementation can
choose whether to send a 32-bit or 64-bit Data ACK".

Offsets are in the peer's data sequence space. `receivedWide k` holds when a
copy of the octet at offset `k` was received under a mapping with a 64-bit DSN
(DSS with "m" set; the MP_CAPABLE data parameters carry no DSN field and are
not 64-bit). `prevAckOff` is the offset of the highest Data ACK this host sent
before, `ackOff` the offset of the one it sends now. The Data ACK acknowledges
every octet from `prevAckOff` up to `ackOff`; if any one of them was received
with a 64-bit DSN, the Data ACK is 64 bits. When every newly acknowledged octet
came with a 32-bit DSN, either width is allowed unless this ACK responds to a
64-bit mapping (`replyTo`). That also covers repeated Data ACK values. -/
def DataAckWidthOk (receivedWide : Nat → Bool) (prevAckOff ackOff : Nat) (dataAck : SeqField)
    (replyTo : Option Dss) :
    Prop :=
  ((∃ k, prevAckOff ≤ k ∧ k < ackOff ∧ receivedWide k = true) ∨
    (∃ d m, replyTo = some d ∧ d.mapping = some m ∧ m.dsn.wide = true)) →
      dataAck.wide = true

/- RFC 8684 §3.3.1, verbatim:

   An implementation MUST send the full 64-bit data sequence number if
   it is transmitting at a sufficiently high rate that the 32-bit value
   could wrap within the Maximum Segment Lifetime (MSL) [RFC7323].  The
   lengths of the DSNs used in these values (which may be different) are
   declared with flags in the DSS option.  Implementations MUST accept a
   32-bit DSN and implicitly promote it to a 64-bit quantity by
   incrementing the upper 32 bits of the sequence number each time the
   lower 32 bits wrap.  A sanity check MUST be implemented to ensure
   that a wrap occurs at an expected time (e.g., the sequence number
   jumps from a very high number to a very low number) and is not
   triggered by out-of-order packets.
-/
/-- §3.3.1: "An implementation MUST send the full 64-bit data sequence number
if it is transmitting at a sufficiently high rate that the 32-bit value could
wrap within the Maximum Segment Lifetime (MSL)" (applies to the mapping DSN
and the Data ACK). `octetsPerMsl` is the most data sequence space the
connection moves through within one MSL at its sending rate. The 32-bit value
could wrap once that reaches 2^32. -/
def WideWhenWrapRisk (octetsPerMsl : Nat) (d : Dss) : Prop :=
  2 ^ 32 ≤ octetsPerMsl →
    (∀ a, d.dataAck = some a → a.wide = true) ∧ (∀ m, d.mapping = some m → m.dsn.wide = true)

/- RFC 8684 §3.7, verbatim:

   *  A sender MUST include a DSS option with Data Sequence Mapping in
      every segment until one of the sent segments has been acknowledged
      with a DSS option containing a Data ACK.  Upon reception of the
      acknowledgment, the sender has the confirmation that the DSS
      option passes in both directions and may choose to send fewer DSS
      options than once per segment.
-/
/-- §3.7: until a segment it sent has been acknowledged with a DSS carrying a
Data ACK, every data segment carries a mapping. The MP_CAPABLE data form
substitutes for DSS on the first data and its copies (§3.1); `CapableSendOk`
restricts where it may be used. -/
def MappingRequiredUntilDataAck (dataAckSeen : Bool) (seg : SegmentView)
    (opts : List MptcpOption) : Prop :=
  dataAckSeen = false → seg.payload ≠ [] →
    (∃ d, MptcpOption.dss d ∈ opts ∧ d.mapping.isSome) ∨
    (∃ f ka kb len cs, MptcpOption.capable (.ackDataV1 f ka kb len cs) ∈ opts)

/- RFC 8684 §3.3.1, verbatim:

   The mapping provided by a Data Sequence Mapping MUST apply to some or
   all of the subflow sequence space in the TCP segment that carries the
   option.  It does not need to be included in every MPTCP packet, as
   long as the subflow sequence space in that packet is covered by a
   mapping known at the receiver.  This can be used to reduce overhead
   in cases where the mapping is known in advance.  One such case is
   when there is a single subflow between the hosts, and another is when
   segments of data are scheduled in larger-than-packet-sized chunks.
-/
/-- §3.3.1: the mapping "does not need to be included in every MPTCP packet,
as long as the subflow sequence space in that packet is covered by a mapping
known at the receiver". So every subflow data octet a sender sends is covered
by a finite mapping known at the receiver or carried on this segment, unless
an infinite mapping is in effect on the subflow (§3.7). `declared` contains
only those mappings at this send event (DSS or MP_CAPABLE data parameters),
never a future declaration. The receiver's permission to buffer unmapped
arrivals accommodates reordering; it does not authorize the sender to omit
a mapping that is not yet known. -/
def DataCoveredByMapping (declared : List Declared) (infiniteInEffect : Bool) (seg : SegmentView) :
    Prop :=
  infiniteInEffect = false → ∀ i, i < seg.payload.length →
    ∃ d ∈ declared, d.wellFormed ∧ d.dataLevelLength ≠ 0 ∧ d.covers (seg.relSeq + i)

/-! ## Receiving mapped data (§3.3.1, §3.3.4) -/

/- RFC 8684 §3.3.1, verbatim:

   A mapping is fixed, in that the subflow sequence number is bound to
   the data sequence number after the mapping has been processed.  A
   sender MUST NOT change this mapping after it has been declared;
   however, the same data sequence number can be mapped to by different
   subflows for retransmission purposes (see Section 3.3.6).  This would
   also permit the same data to be sent simultaneously on multiple
   subflows for resilience or efficiency purposes, especially in the
   case of lossy links.  Although the detailed specification of such
   operation is outside the scope of this document, an implementation
   SHOULD treat the first data that is received at a subflow for the
   data sequence space as the data that should be delivered to the
   application, and any subsequent data for that sequence space SHOULD
   be ignored.
-/
/-- §3.3.1: "an implementation SHOULD treat the first data that is received at
a subflow for the data sequence space as the data that should be delivered to
the application, and any subsequent data for that sequence space SHOULD be
ignored." `arrivals` is every octet received and accepted for one data
sequence number, in order of arrival; `delivered` is the octet the application
is given for it. -/
def FirstDataDelivered (arrivals : List UInt8) (delivered : Option UInt8) : Prop :=
  ∀ b, delivered = some b → arrivals.head? = some b

/- RFC 8684 §3.3.1, verbatim:

   Note that checksumming relies on the TCP subflow containing
   contiguous data; therefore, a TCP subflow MUST NOT use the Urgent
   Pointer to interrupt an existing mapping.  Further note, however,
   that if Urgent data is received on a subflow, it SHOULD be mapped to
   the data sequence space and delivered to the application, analogous
   to Urgent data in regular TCP.
-/
/-- §3.3.1: "if Urgent data is received on a subflow, it SHOULD be mapped to
the data sequence space and delivered to the application, analogous to Urgent
data in regular TCP." `urgentPoint` is the unwrapped subflow position the
Urgent Pointer of a received segment gives and `reported` the data sequence
number the application is told. Where a finite mapping declared on the subflow
covers the point, the application is told the DSN it maps to. -/
def UrgentDeliveredOk (declared : List Declared) (urgentPoint : Nat)
    (reported : Option UInt64) : Prop :=
  ∀ d ∈ declared, d.dataLevelLength ≠ 0 → d.covers urgentPoint →
    reported = some (d.dsn64 + UInt64.ofNat (urgentPoint - d.subflowOffset))

/- RFC 8684 §3.3.1, verbatim:

   To avoid possible deadlock scenarios, subflow-level processing should
   be undertaken separately from processing at the connection level.
   Therefore, even if a mapping does not exist from the subflow space to
   the data-level space, the data SHOULD still be ACKed at the subflow
   (if it is in-window).  This data cannot, however, be acknowledged at
   the data level (Section 3.3.2) because its data sequence numbers are
   unknown.  Implementations MAY hold onto such unmapped data for a
   short while, in the expectation that a mapping will arrive shortly.
   Such unmapped data cannot be counted as being within the connection-
   level receive window because this is relative to the data sequence
   numbers, so if the receiver runs out of memory to hold this data, it
   will have to be discarded.  If a mapping for that subflow-level
   sequence space does not arrive within a receive window of data, that
   subflow SHOULD be treated as broken, closed with a RST, and any
   unmapped data silently discarded.
-/
/-- §3.3.1: "even if a mapping does not exist from the subflow space to the
data-level space, the data SHOULD still be ACKed at the subflow (if it is
in-window)". -/
def UnmappedDataAckedOk (inSubflowWindow mapped subflowAcked : Bool) : Prop :=
  inSubflowWindow = true → mapped = false → subflowAcked = true

/- RFC 8684 §3.3.1, verbatim:

   To avoid possible deadlock scenarios, subflow-level processing should
   be undertaken separately from processing at the connection level.
   Therefore, even if a mapping does not exist from the subflow space to
   the data-level space, the data SHOULD still be ACKed at the subflow
   (if it is in-window).  This data cannot, however, be acknowledged at
   the data level (Section 3.3.2) because its data sequence numbers are
   unknown.  Implementations MAY hold onto such unmapped data for a
   short while, in the expectation that a mapping will arrive shortly.
   Such unmapped data cannot be counted as being within the connection-
   level receive window because this is relative to the data sequence
   numbers, so if the receiver runs out of memory to hold this data, it
   will have to be discarded.  If a mapping for that subflow-level
   sequence space does not arrive within a receive window of data, that
   subflow SHOULD be treated as broken, closed with a RST, and any
   unmapped data silently discarded.
-/
/- RFC 8684 §3.7, verbatim:

   *  If a subflow breaks during operation, e.g., if it is rerouted and
      MPTCP options are no longer permitted, then once this is detected
      (by the subflow-level receive buffer filling up, since there is no
      mapping available in order to DATA_ACK this data), the subflow
      SHOULD be treated as broken and closed with a RST, since no data
      can be delivered to the application layer and no fallback signal
      can be reliably sent.  This RST SHOULD include the MP_TCPRST
      option (Section 3.6) with a "Middlebox interference" reason code.
-/
/-- §3.3.1: "If a mapping for that subflow-level sequence space does not
arrive within a receive window of data, that subflow SHOULD be treated as
broken, closed with a RST, and any unmapped data silently discarded." §3.7
says the same of a subflow that stops carrying options: "the subflow SHOULD be
treated as broken and closed with a RST ... This RST SHOULD include the
MP_TCPRST option (Section 3.6) with a 'Middlebox interference' reason code."
`unmapped` counts the octets held on the subflow with no mapping and
`receiveWindow` is the receive window; `keptUnmapped` is whether any of that
data is kept. -/
def NoMappingReply (unmapped receiveWindow : Nat) (reply : Option Reply)
    (keptUnmapped fallenBack : Bool) : Prop :=
  receiveWindow ≤ unmapped →
    keptUnmapped = false ∧
      ∃ opts, reply = some (.rst opts) ∧ RstReasonOk fallenBack .middleboxInterference opts

/- RFC 8684 §3.3.4, verbatim:

   When deciding to accept packets at the subflow level, regular TCP
   checks the sequence number in the packet against the allowed receive
   window.  With MPTCP, such a check is done using only the connection-
   level window.  A sanity check SHOULD be performed at the subflow
   level to ensure that the subflow and mapped sequence numbers meet the
   following test: SSN - SUBFLOW_ACK <= DSN - DATA_ACK, where SSN is the
   subflow sequence number of the received packet and SUBFLOW_ACK is the
   RCV.NXT (next expected sequence number) of the subflow (with the
   equivalent connection-level definitions for DSN and DATA_ACK).
-/
/-- §3.3.4: "A sanity check SHOULD be performed at the subflow level to ensure
that the subflow and mapped sequence numbers meet the following test:
SSN - SUBFLOW_ACK <= DSN - DATA_ACK, where SSN is the subflow sequence number
of the received packet and SUBFLOW_ACK is the RCV.NXT (next expected sequence
number) of the subflow (with the equivalent connection-level definitions for
DSN and DATA_ACK)." All four are unwrapped positions. A mapping is accepted
only if it meets the test. -/
def SubflowSanityOk (ssn subflowAck dsn dataAck : Nat) (accepted : Bool) : Prop :=
  accepted = true → (ssn : Int) - subflowAck ≤ (dsn : Int) - dataAck

/- RFC 8684 §3.7, verbatim:

   After a sender signals an infinite mapping, it MUST only use subflow
   ACKs to clear its send buffer.  This is because Data ACKs may become
   misaligned with the subflow ACKs when middleboxes insert or delete
   data.  The receiver SHOULD stop generating Data ACKs after it
   receives an infinite mapping.
-/
/- RFC 8684 §4, verbatim:

   ACK:  The ACK field in the TCP header acknowledges only the subflow
      sequence number -- not the data-level sequence space.
      Implementations SHOULD NOT attempt to infer a data-level
      acknowledgment from the subflow ACKs.  This separates subflow-
      level and connection-level processing at an end host.
-/
/-- §4: "Implementations SHOULD NOT attempt to infer a data-level
acknowledgment from the subflow ACKs." §3.7 gives the one case where subflow
ACKs clear the send buffer: "After a sender signals an infinite mapping, it
MUST only use subflow ACKs". `advancedBy` is what moved the sender's
connection-level acknowledgment point. -/
inductive DataAckSource where
  | dataAck
  | subflowAck
  deriving DecidableEq, Repr

def DataAckInferenceOk (signalledInfinite : Bool) (advancedBy : DataAckSource) : Prop :=
  advancedBy = .subflowAck → signalledInfinite = true

/-! ## What a Data ACK means (§3.3.2, §3.3.3) -/

/- RFC 8684 §3.3.2, verbatim:

   To provide full end-to-end resilience, MPTCP provides a connection-
   level acknowledgment, to act as a cumulative ACK for the connection
   as a whole.  This is done via the "Data ACK" field of the DSS option
   (Figure 9).  The Data ACK is analogous to the behavior of the
   standard TCP cumulative ACK -- indicating how much data has been
   successfully received (with no holes).  This can be compared to the
   subflow-level ACK, which acts in a fashion analogous to TCP SACK,
   given that there may still be holes in the data stream at the
   connection level.  The Data ACK specifies the next data sequence
   number it expects to receive.
-/
/-- §3.3.2: the Data ACK is "a cumulative ACK for the connection as a whole",
"indicating how much data has been successfully received (with no holes)";
"The Data ACK specifies the next data sequence number it expects to receive."

`accepted k` holds when the octet at offset `k` of the peer's data sequence
space has been received and accepted at the connection level: offset 0 (the
SYN) once the MP_CAPABLE handshake is done, a data octet once it is in the
connection-level queue, the DATA_FIN octet once its DSS is. The Data ACK a host
sends is the DSN of the first offset not accepted, every offset before it
accepted. -/
def DataAckValue (peerIdsn : UInt64) (accepted : Nat → Prop) (ack : UInt64) : Prop :=
  ∃ n, 1 ≤ n ∧ ack = dsnAt peerIdsn n ∧ (∀ k, k < n → accepted k) ∧ ¬ accepted n

/- RFC 8684 §3.3.3, verbatim:

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.
-/
/-- §3.3.3: a DATA_FIN "is only DATA_ACKed once all data has been successfully
received at the connection level": a Data ACK beyond the DATA_FIN's offset
`finOffset` requires every offset up to it accepted. -/
def DataFinAckOk (peerIdsn : UInt64) (accepted : Nat → Prop) (finOffset : Nat)
    (ack : UInt64) (ackOffset : Nat) : Prop :=
  ack = dsnAt peerIdsn ackOffset ∧
    (finOffset < ackOffset → ∀ k, k ≤ finOffset → accepted k)

/-! ## Connection-level window and send buffer (§3.3.2, §3.3.4 to §3.3.6) -/

/- RFC 8684 §3.3.4, verbatim:

   The receive window is relative to the DATA_ACK.  As in TCP, a
   receiver MUST NOT shrink the right edge of the receive window (i.e.,
   DATA_ACK + receive window).  The receiver will use the data sequence
   number to tell if a packet should be accepted at the connection
   level.
-/
/-- §3.3.4: "The receive window is relative to the DATA_ACK": DSN `d` is in
the connection-level window iff DATA_ACK ≤ d < DATA_ACK + window, modulo
2^64. -/
def dsnInWindow (dataAck : UInt64) (rwnd : Nat) (d : UInt64) : Prop :=
  (d.toNat + 2 ^ 64 - dataAck.toNat) % 2 ^ 64 < rwnd

/- RFC 8684 §3.3.4, verbatim:

   In regular TCP, once a segment is deemed in-window, it is put in
   either the in-order receive queue or the out-of-order queue.  In
   Multipath TCP, the same thing happens, but at the connection level: a
   segment is placed in the connection-level in-order or out-of-order
   queue if it is in-window at both the connection level and the subflow
   level.  The stack still has to remember, for each subflow, which
   segments were received successfully so that it can ACK them at the
   subflow level appropriately.  Typically, this will be implemented by
   keeping per-subflow out-of-order queues (containing only message
   headers -- not the payloads) and remembering the value of the
   cumulative ACK.
-/
/- RFC 8684 §3.8, verbatim:

   *  DSN out of window (during normal operation): drop the data; do not
      send Data ACKs
-/
/-- §3.3.4: "a segment is placed in the connection-level in-order or
out-of-order queue if it is in-window at both the connection level and the
subflow level"; §3.8: "DSN out of window (during normal operation): drop the
data". An octet is accepted at the connection level only if it is in window
at both levels. -/
def AcceptOctetOk (connInWindow subflowInWindow accepted : Bool) : Prop :=
  accepted = true → connInWindow = true ∧ subflowInWindow = true

/- RFC 8684 §3.8, verbatim:

   *  DSN out of window (during normal operation): drop the data; do not
      send Data ACKs
-/
/-- §3.8: for a DSN out of window, "do not send Data ACKs": the reply to a
segment whose mapped data is all out of the connection-level window carries
no Data ACK. -/
def OutOfWindowReplyOk (allOutOfWindow : Bool) (reply : List MptcpOption) : Prop :=
  allOutOfWindow = true → ∀ d, MptcpOption.dss d ∈ reply → d.dataAck = none

/- RFC 8684 §3.3.4, verbatim:

   The receive window is relative to the DATA_ACK.  As in TCP, a
   receiver MUST NOT shrink the right edge of the receive window (i.e.,
   DATA_ACK + receive window).  The receiver will use the data sequence
   number to tell if a packet should be accepted at the connection
   level.
-/
/-- §3.3.4: "a receiver MUST NOT shrink the right edge of the receive window
(i.e., DATA_ACK + receive window)". Offsets in the peer's data space; `prev`
is the right edge last advertised. -/
def RightEdgeOk (prevAckOff prevWnd ackOff wnd : Nat) : Prop :=
  prevAckOff + prevWnd ≤ ackOff + wnd

/- RFC 8684 §3.3.2, verbatim:

   The Data ACK proves that the data, and all required MPTCP signaling,
   have been received and accepted by the remote end.  One key use of
   the Data ACK signal is that it is used to indicate the left edge of
   the advertised receive window.  As explained in Section 3.3.4, the
   receive window is shared by all subflows and is relative to the Data
   ACK.  Because of this, an implementation MUST NOT use the RCV.WND
   field of a TCP segment at the connection level if it does not also
   carry a DSS option with a Data ACK field.  Furthermore, separating
   the connection-level acknowledgments from the subflow level allows
   processing to be done separately, and a receiver has the freedom to
   drop segments after acknowledgment at the subflow level -- for
   example, due to memory constraints when many segments arrive out of
   order.
-/
/-- §3.3.2: "an implementation MUST NOT use the RCV.WND field of a TCP segment
at the connection level if it does not also carry a DSS option with a Data ACK
field." -/
def UsesRcvWndOk (opts : List MptcpOption) (usedAtConnectionLevel : Bool) : Prop :=
  usedAtConnectionLevel = true → ∃ d a, MptcpOption.dss d ∈ opts ∧ d.dataAck = some a

/- RFC 8684 §3.3.5, verbatim:

   MPTCP uses a single receive window across all subflows, and if the
   receive window was guaranteed to be unchanged end to end, a host
   could always read the most recent receive window value.  However,
   some classes of middleboxes may alter the TCP-level receive window.
   Typically, these will shrink the offered window, although for short
   periods of time it may be possible for the window to be larger
   (however, note that this would not continue for long periods, since
   ultimately the middlebox must keep up with delivering data to the
   receiver).  Therefore, if receive window sizes differ on multiple
   subflows, when sending data MPTCP SHOULD take the largest of the most
   recent window sizes as the one to use in calculations.  This rule is
   implicit in the requirement not to reduce the right edge of the
   window.

   The sender MUST also remember the receive windows advertised by each
   subflow.  The allowed window for subflow i is (ack_i, ack_i +
   rcv_wnd_i), where ack_i is the subflow-level cumulative ACK of
   subflow i.  This ensures that data will not be sent to a middlebox
   unless there is enough buffering for the data.

   Putting the two rules together, we get the following: a sender is
   allowed to send data segments with data-level sequence numbers
   between (DATA_ACK, DATA_ACK + receive_window).  Each of these
   segments will be mapped onto subflows, as long as subflow sequence
   numbers are in the allowed windows for those subflows.  Note that
   subflow sequence numbers do not generally affect flow control if the
   same receive window is advertised across all subflows.  They will
   perform flow control for those subflows with a smaller advertised
   receive window.
-/
/-- §3.3.5: "The sender MUST also remember the receive windows advertised by
each subflow. The allowed window for subflow i is (ack_i, ack_i + rcv_wnd_i)",
and "a sender is allowed to send data segments with data-level sequence
numbers between (DATA_ACK, DATA_ACK + receive_window)". For each octet sent:
`dsnOff` its unwrapped offset, `dataAckOff` the received Data ACK's unwrapped
offset, `ssn` its relative subflow sequence number, `subAck` and
`subWnd` the subflow's cumulative ACK and window. `edges` are the
connection-level right edges (DATA_ACK + window, as offsets) the sender has
received. "MPTCP SHOULD take the largest of the most recent window sizes as
the one to use in calculations. This rule is implicit in the requirement not
to reduce the right edge of the window": an octet may be sent when it lies
below the largest edge received, which is to say below some edge received.
New data cannot precede the Data ACK. Previously sent data may still need
retransmission at its original SSN on this subflow (§3.3.6): `previous`
contains those earlier (data offset, subflow sequence number) pairs still
outstanding at the TCP level, not all historical transmissions. -/
def SendInWindowOk (edges : List Nat) (subAck : UInt32) (subWnd : Nat) (dsnOff : Nat)
    (ssn : UInt32) (dataAckOff : Nat) (previous : List (Nat × UInt32)) : Prop :=
  (dataAckOff ≤ dsnOff ∨ (dsnOff, ssn) ∈ previous) ∧
  (∃ e ∈ edges, dsnOff < e) ∧ (ssn.toNat + 2 ^ 32 - subAck.toNat) % 2 ^ 32 < subWnd

/- RFC 8684 §3.3.5, verbatim:

   The sender MUST also remember the receive windows advertised by each
   subflow.  The allowed window for subflow i is (ack_i, ack_i +
   rcv_wnd_i), where ack_i is the subflow-level cumulative ACK of
   subflow i.  This ensures that data will not be sent to a middlebox
   unless there is enough buffering for the data.
-/
/-- RFC 8684 §3.3.5: retain each subflow's most recent advertised window,
even if a larger connection-level window is used for scheduling. -/
def SubflowWindowsStored (subflows : List Nat) (advertised stored : Nat → Nat) : Prop :=
  ∀ s ∈ subflows, stored s = advertised s

/- RFC 8684 §3.3.5, verbatim:

   The send buffer MUST, at a minimum, be as big as the receive buffer,
   to enable the sender to reach maximum throughput.
-/
/-- §3.3.5: "The send buffer MUST, at a minimum, be as big as the receive
buffer". `receiveBuffer` is the receive buffer capacity, not merely a current
advertised window that may be reduced by occupancy or a middlebox. -/
def SendBufferSizeOk (sendBuffer receiveBuffer : Nat) : Prop := receiveBuffer ≤ sendBuffer

/- RFC 8684 §3.3.2, verbatim:

   An MPTCP sender MUST NOT free data from the send buffer until it has
   been acknowledged by both a Data ACK received on any subflow and at
   the subflow level by all subflows on which the data was sent.  The
   former condition ensures liveness of the connection, and the latter
   condition ensures liveness and self-consistence of a subflow when
   data needs to be retransmitted.  Note, however, that if some data
   needs to be retransmitted multiple times over a subflow, there is a
   risk of blocking the send window.  In this case, the MPTCP sender can
   decide to terminate the subflow that is behaving badly by sending a
   RST, using an appropriate MP_TCPRST (Section 3.6) error code.
-/
/-- A range of sent data in the send buffer. -/
structure SentChunk where
  /-- Covered by a Data ACK received on any subflow. -/
  dataAcked : Bool
  /-- The subflows it was sent on. -/
  sentOn : List Nat
  subflowAcked : Nat → Bool
  /-- Declared failed (§3.3.6: after the retransmission bound or an ICMP
  error). -/
  subflowFailed : Nat → Bool

/- RFC 8684 §3.3.2, verbatim:

   An MPTCP sender MUST NOT free data from the send buffer until it has
   been acknowledged by both a Data ACK received on any subflow and at
   the subflow level by all subflows on which the data was sent.  The
   former condition ensures liveness of the connection, and the latter
   condition ensures liveness and self-consistence of a subflow when
   data needs to be retransmitted.  Note, however, that if some data
   needs to be retransmitted multiple times over a subflow, there is a
   risk of blocking the send window.  In this case, the MPTCP sender can
   decide to terminate the subflow that is behaving badly by sending a
   RST, using an appropriate MP_TCPRST (Section 3.6) error code.
-/
/- RFC 8684 §3.7, verbatim:

   After a sender signals an infinite mapping, it MUST only use subflow
   ACKs to clear its send buffer.  This is because Data ACKs may become
   misaligned with the subflow ACKs when middleboxes insert or delete
   data.  The receiver SHOULD stop generating Data ACKs after it
   receives an infinite mapping.
-/
/-- §3.3.2: "An MPTCP sender MUST NOT free data from the send buffer until it
has been acknowledged by both a Data ACK received on any subflow and at the
subflow level by all subflows on which the data was sent." §3.3.6 repeats it,
and lets the sender delete a failed subflow's outstanding segments once it has
declared the subflow failed. §3.7: "After a sender signals an infinite
mapping, it MUST only use subflow ACKs to clear its send buffer." -/
def MayFree (signalledInfinite : Bool) (c : SentChunk) (freed : Bool) : Prop :=
  freed = true →
    (signalledInfinite = false → c.dataAcked = true) ∧
    ∀ s ∈ c.sentOn, c.subflowAcked s = true ∨ c.subflowFailed s = true

/- RFC 8684 §3.3.6, verbatim:

   The Data Sequence Mapping allows senders to resend data with the same
   data sequence number on a different subflow.  When doing this, a host
   MUST still retransmit the original data on the original subflow, in
   order to preserve the subflow's integrity (middleboxes could replay
   old data and/or could reject holes in subflows), and a receiver will
   ignore these retransmissions.  While this is clearly suboptimal, for
   compatibility reasons this is sensible behavior.  Optimizations could
   be negotiated in future versions of this protocol.  Note also that
   this property would also permit a sender to always send the same
   data, with the same data sequence number, on multiple subflows, if
   desired for reliability reasons.
-/
/-- §3.3.6: when a host resends data on a different subflow, it "MUST still
retransmit the original data on the original subflow": data sent on a subflow
stays queued for retransmission on that subflow until it acknowledges the data
or is declared failed. -/
def KeepsOriginalRetransmission (subflowAcked failed queuedOnOriginal : Bool) : Prop :=
  subflowAcked = false → failed = false → queuedOnOriginal = true

/- RFC 8684 §3.3.1, verbatim:

   Note that checksumming relies on the TCP subflow containing
   contiguous data; therefore, a TCP subflow MUST NOT use the Urgent
   Pointer to interrupt an existing mapping.  Further note, however,
   that if Urgent data is received on a subflow, it SHOULD be mapped to
   the data sequence space and delivered to the application, analogous
   to Urgent data in regular TCP.
-/
/-- §3.3.1: "a TCP subflow MUST NOT use the Urgent Pointer to interrupt an
existing mapping". A segment with URG set designates an urgent point (the
relative subflow sequence number the Urgent Pointer gives) that is not
strictly inside any finite mapping declared on the subflow. -/
def UrgentOk (declared : List Declared) (urg : Bool) (urgentPoint : Nat) : Prop :=
  urg = true → ∀ d ∈ declared, d.dataLevelLength ≠ 0 →
    ¬ (d.subflowOffset < urgentPoint ∧ urgentPoint < d.subflowOffset + d.subflowLen)

/-! ## Closing (§3.3.3, §3.4.2) -/

/- RFC 8684 §3.3.3, verbatim:

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.
-/
/-- A segment a host has sent and not yet seen DATA_ACKed. -/
structure Outstanding where
  carriesDataFin : Bool

/- RFC 8684 §3.3.3, verbatim:

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.
-/
/-- §3.3.3: "a host MUST NOT close all functioning subflows unless it is safe
to do so, i.e., until all outstanding data has been DATA_ACKed or until the
segment with the DATA_FIN flag set is the only outstanding segment." -/
def MayCloseAllSubflows (outstanding : List Outstanding) (closesAll : Bool) : Prop :=
  closesAll = true → outstanding = [] ∨ ∃ o, outstanding = [o] ∧ o.carriesDataFin = true

/- RFC 8684 §3.3.3, verbatim:

   A DATA_FIN has the same semantics and behavior as a regular TCP FIN,
   but at the connection level.  Notably, it is only DATA_ACKed once all
   data has been successfully received at the connection level.  Note,
   therefore, that a DATA_FIN is decoupled from a subflow FIN.  It is
   only permissible to combine these signals on one subflow if there is
   no data outstanding on other subflows.  Otherwise, it may be
   necessary to retransmit data on different subflows.  Essentially, a
   host MUST NOT close all functioning subflows unless it is safe to do
   so, i.e., until all outstanding data has been DATA_ACKed or until the
   segment with the DATA_FIN flag set is the only outstanding segment.
-/
/-- §3.3.3: "a DATA_FIN is decoupled from a subflow FIN. It is only
permissible to combine these signals on one subflow if there is no data
outstanding on other subflows. Otherwise, it may be necessary to retransmit
data on different subflows."

A segment the host sends on subflow `on` that carries both a DSS with F = 1
(`dataFin`) and the TCP FIN flag (`subflowFin`) is allowed only if no other
subflow of the connection has data outstanding. `outstandingOn s` holds when
data the host sent on subflow `s` has not yet been DATA_ACKed. -/
def CombineFinOk (subflows : List Nat) (on : Nat) (outstandingOn : Nat → Bool)
    (dataFin subflowFin : Bool) : Prop :=
  dataFin = true → subflowFin = true → ∀ s ∈ subflows, s ≠ on → outstandingOn s = false

/- RFC 8684 §3.3.3, verbatim:

   Once a DATA_FIN has been acknowledged, all remaining subflows MUST be
   closed with standard FIN exchanges.  Both hosts SHOULD send FINs on
   all subflows, as a courtesy, to allow middleboxes to clean up state
   even if an individual subflow has failed.  Reducing the timeouts
   (MSL) on subflows at end hosts after receiving a DATA_FIN is also
   encouraged.  In particular, any subflows where there is still
   outstanding data queued (which has been retransmitted on other
   subflows in order to get the DATA_FIN acknowledged) MAY be closed
   with a RST with an MP_TCPRST (Section 3.6) error code for "too much
   outstanding data".
-/
/-- How a host closes a subflow. -/
inductive SubflowClose where
  | fin
  | rst (opts : List MptcpOption)
  /-- Asking the peer to close it by sending REMOVE_ADDR for its address. -/
  | removeAddr

/- RFC 8684 §3.3.3, verbatim:

   Once a DATA_FIN has been acknowledged, all remaining subflows MUST be
   closed with standard FIN exchanges.  Both hosts SHOULD send FINs on
   all subflows, as a courtesy, to allow middleboxes to clean up state
   even if an individual subflow has failed.  Reducing the timeouts
   (MSL) on subflows at end hosts after receiving a DATA_FIN is also
   encouraged.  In particular, any subflows where there is still
   outstanding data queued (which has been retransmitted on other
   subflows in order to get the DATA_FIN acknowledged) MAY be closed
   with a RST with an MP_TCPRST (Section 3.6) error code for "too much
   outstanding data".
-/
/-- §3.3.3: "Once a DATA_FIN has been acknowledged, all remaining subflows MUST
be closed with standard FIN exchanges", except that "any subflows where there
is still outstanding data queued ... MAY be closed with a RST with an
MP_TCPRST (Section 3.6) error code for 'too much outstanding data'". The RFC
does not say whose DATA_FIN, so this holds for every subflow closed after
either host's DATA_FIN has been acknowledged. -/
def CloseAfterDataFinOk (queued : Bool) : SubflowClose → Prop
  | .fin => True
  | .rst opts =>
    queued = true ∧ ∃ t, MptcpOption.tcpRst t .tooMuchOutstandingData ∈ opts
  | .removeAddr => False

/- RFC 8684 §3.3.3, verbatim:

   Once a DATA_FIN has been acknowledged, all remaining subflows MUST be
   closed with standard FIN exchanges.  Both hosts SHOULD send FINs on
   all subflows, as a courtesy, to allow middleboxes to clean up state
   even if an individual subflow has failed.  Reducing the timeouts
   (MSL) on subflows at end hosts after receiving a DATA_FIN is also
   encouraged.  In particular, any subflows where there is still
   outstanding data queued (which has been retransmitted on other
   subflows in order to get the DATA_FIN acknowledged) MAY be closed
   with a RST with an MP_TCPRST (Section 3.6) error code for "too much
   outstanding data".
-/
/-- §3.3.3: and they MUST all be closed. Once this host's own DATA_FIN has been
acknowledged, `plan s` (how it closes subflow s) is defined for every
remaining subflow and is one of the allowed closes. -/
def ClosesAllAfterDataFinAck (remaining : List Nat) (queued : Nat → Bool)
    (plan : Nat → Option SubflowClose) : Prop :=
  ∀ s ∈ remaining, ∃ c, plan s = some c ∧ CloseAfterDataFinOk (queued s) c

end MptcpSpec

end
