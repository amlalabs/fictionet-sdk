import TcpProtoSpec.Core.Segment

namespace TcpProtoSpec

/-! ## Timestamps (RFC 7323 §3, §4, §5) -/

/- RFC 7323 §3.2, verbatim:

  The TSecr field is valid if the ACK bit is set in the TCP header.  If
  the ACK bit is not set in the outgoing TCP header, the sender of that
  segment SHOULD set the TSecr field to zero.  When the ACK bit is set
  in an outgoing segment, the sender MUST echo a recently received
  TSval sent by the remote TCP in the TSval field of a Timestamps
  option.  The exact rules on which TSval MUST be echoed are given in
  Section 4.3.  When the ACK bit is not set, the receiver MUST ignore
  the value of the TSecr field.
-/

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

/- RFC 7323 §5.5, verbatim:

  5.5.  Outdated Timestamps

     If a connection remains idle long enough for the timestamp clock of
     the other TCP to wrap its sign bit, then the value saved in TS.Recent
     will become too old; as a result, the PAWS mechanism will cause all
     subsequent segments to be rejected, freezing the connection (until
     the timestamp clock wraps its sign bit again).

     With the chosen range of timestamp clock frequencies (1 sec to 1 ms),
     the time to wrap the sign bit will be between 24.8 days and 24800
     days.  A TCP connection that is idle for more than 24 days and then
     comes to life is exceedingly unusual.  However, it is undesirable in
     principle to place any limitation on TCP connection lifetimes.

     We therefore require that an implementation of PAWS include a
     mechanism to "invalidate" the TS.Recent value when a connection is
     idle for more than 24 days.  (An alternative solution to the problem
     of outdated timestamps would be to send keep-alive segments at a very
     low rate, but still more often than the wrap-around time for
     timestamps, e.g., once a day.  This would impose negligible overhead.
     However, the TCP specification has never included keep-alives, so the
     solution based upon invalidation was chosen.)

     Note that a TCP does not know the frequency, and therefore the wrap-
     around time, of the other TCP, so it must assume the worst.  The
     validity of TS.Recent needs to be checked only if the basic PAWS
     timestamp check fails, i.e., only if SEG.TSval < TS.Recent.  If
     TS.Recent is found to be invalid, then the segment is accepted,
     regardless of the failure of the timestamp check, and rule R3 updates
     TS.Recent with the TSval from the new segment.

     To detect how long the connection has been idle, the TCP MAY update a
     clock or timestamp value associated with the connection whenever
     TS.Recent is updated, for example.  The details will be
     implementation dependent.
-/

/-- 24 days in milliseconds (RFC 7323 §5.5). -/
def tsIdleLimitMs : Nat := 24 * 24 * 60 * 60 * 1000

/- RFC 7323 §3.2, verbatim:

  If a TSopt is received on a connection where TSopt was not negotiated
  in the initial three-way handshake, the TSopt MUST be ignored and the
  packet processed normally.
-/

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
  /-- RFC 7323 R4/R5: accept, in sequence or queued out of sequence. -/
  | accept
  /-- RFC 7323 §3.2: "If a non-<RST> segment is received without a TSopt, a
  TCP SHOULD silently drop the segment" (`missingTs`). -/
  | dropMissingTs
deriving DecidableEq, Repr

/- RFC 7323 §4.3, verbatim:

  (1)  The connection state is augmented with two 32-bit slots:

       TS.Recent holds a timestamp to be echoed in TSecr whenever a
       segment is sent, and Last.ACK.sent holds the ACK field from the
       last segment sent.  Last.ACK.sent will equal RCV.NXT except when
       <ACK>s have been delayed.

  (2)  If:

           SEG.TSval >= TS.Recent and SEG.SEQ <= Last.ACK.sent

       then SEG.TSval is copied to TS.Recent; otherwise, it is ignored.

  (3)  When a TSopt is sent, its TSecr field is set to the current
       TS.Recent value.
-/

/- RFC 7323 §5.3, verbatim:

  5.3.  Basic PAWS Algorithm

     If the PAWS algorithm is used, the following processing MUST be
     performed on all incoming segments for a synchronized connection.
     Also, PAWS processing MUST take precedence over the regular TCP
     acceptability check (Section 3.3 in [RFC0793]), which is performed
     after verification of the received Timestamps option:

     R1)  If there is a Timestamps option in the arriving segment,
          SEG.TSval < TS.Recent, TS.Recent is valid (see later
          discussion), and if the RST bit is not set, then treat the
          arriving segment as not acceptable:

             Send an acknowledgment in reply as specified in Section 3.9
             of [RFC0793], page 69, and drop the segment.

             Note: it is necessary to send an <ACK> segment in order to
             retain TCP's mechanisms for detecting and recovering from
             half-open connections.  For an example, see Figure 10 of
             [RFC0793].

     R2)  If the segment is outside the window, reject it (normal TCP
          processing).

     R3)  If an arriving segment satisfies SEG.TSval >= TS.Recent and
          SEG.SEQ <= Last.ACK.sent (see Section 4.3), then record its
          timestamp in TS.Recent.

     R4)  If an arriving segment is in sequence (i.e., at the left window
          edge), then accept it normally.

     R5)  Otherwise, treat the segment as a normal in-window,
          out-of-sequence TCP segment (e.g., queue it for later delivery
          to the user).

     Steps R2, R4, and R5 are the normal TCP processing steps specified by
     [RFC0793].

     It is important to note that the timestamp MUST be checked only when
     a segment first arrives at the receiver, regardless of whether it is
     in sequence or it must be queued for later delivery.

     Consider the following example.

        Suppose the segment sequence: A.1, B.1, C.1, ..., Z.1 has been
        sent, where the letter indicates the sequence number and the digit
        represents the timestamp.  Suppose also that segment B.1 has been
        lost.  The timestamp in TS.Recent is 1 (from A.1), so C.1, ...,
        Z.1 are considered acceptable and are queued.  When B is
        retransmitted as segment B.2 (using the latest timestamp), it
        fills the hole and causes all the segments through Z to be
        acknowledged and passed to the user.  The timestamps of the queued
        segments are *not* inspected again at this time, since they have
        already been accepted.  When B.2 is accepted, TS.Recent is set to
        2.

     This rule allows reasonable performance under loss.  A full window of
     data is in transit at all times, and after a loss a full window less
     one segment will show up out of sequence to be queued at the receiver
     (e.g., up to ~2^30 bytes of data); the Timestamps option must not
     result in discarding this data.

     In certain unlikely circumstances, the algorithm of rules R1-R5 could
     lead to discarding some segments unnecessarily, as shown in the
     following example:

        Suppose again that segments: A.1, B.1, C.1, ..., Z.1 have been
        sent in sequence and that segment B.1 has been lost.  Furthermore,
        suppose delivery of some of C.1, ... Z.1 is delayed until *after*
        the retransmission B.2 arrives at the receiver.  These delayed
        segments will be discarded unnecessarily when they do arrive,
        since their timestamps are now out of date.

     This case is very unlikely to occur.  If the retransmission was
     triggered by a timeout, some of the segments C.1, ... Z.1 must have
     been delayed longer than the RTO time.  This is presumably an
     unlikely event, or there would be many spurious timeouts and
     retransmissions.  If B's retransmission was triggered by the "Fast
     Retransmit" algorithm, i.e., by duplicate <ACK>s, then the queued
     segments that caused these <ACK>s must have been received already.

     Even if a segment were delayed past the RTO, the Fast Retransmit
     mechanism [Jacobson90c] will cause the delayed segments to be
     retransmitted at the same time as B.2, avoiding an extra RTT and,
     therefore, causing a very small performance penalty.

     We know of no case with a significant probability of occurrence in
     which timestamps will cause performance degradation by unnecessarily
     discarding segments.
-/

/-- R3 applies: the segment's TSval is recorded in TS.Recent. -/
def pawsRecords (st : TsState) (s : Segment) (tsVal : Option UInt32) (inWindow : Bool) : Bool :=
  !s.header.flags.rst &&
  match tsVal with
  | none => false
  | some v => (!st.tsRecentValid || le32 st.tsRecent v) && inWindow && le32 s.header.seq st.lastAckSent

/- RFC 7323 §5.3, verbatim:

  5.3.  Basic PAWS Algorithm

     If the PAWS algorithm is used, the following processing MUST be
     performed on all incoming segments for a synchronized connection.
     Also, PAWS processing MUST take precedence over the regular TCP
     acceptability check (Section 3.3 in [RFC0793]), which is performed
     after verification of the received Timestamps option:

     R1)  If there is a Timestamps option in the arriving segment,
          SEG.TSval < TS.Recent, TS.Recent is valid (see later
          discussion), and if the RST bit is not set, then treat the
          arriving segment as not acceptable:

             Send an acknowledgment in reply as specified in Section 3.9
             of [RFC0793], page 69, and drop the segment.

             Note: it is necessary to send an <ACK> segment in order to
             retain TCP's mechanisms for detecting and recovering from
             half-open connections.  For an example, see Figure 10 of
             [RFC0793].

     R2)  If the segment is outside the window, reject it (normal TCP
          processing).

     R3)  If an arriving segment satisfies SEG.TSval >= TS.Recent and
          SEG.SEQ <= Last.ACK.sent (see Section 4.3), then record its
          timestamp in TS.Recent.

     R4)  If an arriving segment is in sequence (i.e., at the left window
          edge), then accept it normally.

     R5)  Otherwise, treat the segment as a normal in-window,
          out-of-sequence TCP segment (e.g., queue it for later delivery
          to the user).

     Steps R2, R4, and R5 are the normal TCP processing steps specified by
     [RFC0793].

     It is important to note that the timestamp MUST be checked only when
     a segment first arrives at the receiver, regardless of whether it is
     in sequence or it must be queued for later delivery.

     Consider the following example.

        Suppose the segment sequence: A.1, B.1, C.1, ..., Z.1 has been
        sent, where the letter indicates the sequence number and the digit
        represents the timestamp.  Suppose also that segment B.1 has been
        lost.  The timestamp in TS.Recent is 1 (from A.1), so C.1, ...,
        Z.1 are considered acceptable and are queued.  When B is
        retransmitted as segment B.2 (using the latest timestamp), it
        fills the hole and causes all the segments through Z to be
        acknowledged and passed to the user.  The timestamps of the queued
        segments are *not* inspected again at this time, since they have
        already been accepted.  When B.2 is accepted, TS.Recent is set to
        2.

     This rule allows reasonable performance under loss.  A full window of
     data is in transit at all times, and after a loss a full window less
     one segment will show up out of sequence to be queued at the receiver
     (e.g., up to ~2^30 bytes of data); the Timestamps option must not
     result in discarding this data.

     In certain unlikely circumstances, the algorithm of rules R1-R5 could
     lead to discarding some segments unnecessarily, as shown in the
     following example:

        Suppose again that segments: A.1, B.1, C.1, ..., Z.1 have been
        sent in sequence and that segment B.1 has been lost.  Furthermore,
        suppose delivery of some of C.1, ... Z.1 is delayed until *after*
        the retransmission B.2 arrives at the receiver.  These delayed
        segments will be discarded unnecessarily when they do arrive,
        since their timestamps are now out of date.

     This case is very unlikely to occur.  If the retransmission was
     triggered by a timeout, some of the segments C.1, ... Z.1 must have
     been delayed longer than the RTO time.  This is presumably an
     unlikely event, or there would be many spurious timeouts and
     retransmissions.  If B's retransmission was triggered by the "Fast
     Retransmit" algorithm, i.e., by duplicate <ACK>s, then the queued
     segments that caused these <ACK>s must have been received already.

     Even if a segment were delayed past the RTO, the Fast Retransmit
     mechanism [Jacobson90c] will cause the delayed segments to be
     retransmitted at the same time as B.2, avoiding an extra RTT and,
     therefore, causing a very small performance penalty.

     We know of no case with a significant probability of occurrence in
     which timestamps will cause performance degradation by unnecessarily
     discarding segments.
-/

/- RFC 7323 §5.2, verbatim:

  5.2.  The PAWS Mechanism

     PAWS uses the TCP Timestamps option described earlier and assumes
     that every received TCP segment (including data and <ACK> segments)
     contains a timestamp SEG.TSval whose values are monotonically non-
     decreasing in time.  The basic idea is that a segment can be
     discarded as an old duplicate if it is received with a timestamp
     SEG.TSval less than some timestamps recently received on this
     connection.

     In the PAWS mechanism, the "timestamps" are 32-bit unsigned integers
     in a modular 32-bit space.  Thus, "less than" is defined the same way
     it is for TCP sequence numbers, and the same implementation
     techniques apply.  If s and t are timestamp values,

                         s < t  if 0 < (t - s) < 2^31,

     computed in unsigned 32-bit arithmetic.

     The choice of incoming timestamps to be saved for this comparison
     MUST guarantee a value that is monotonically non-decreasing.  For
     example, an implementation might save the timestamp from the segment
     that last advanced the left edge of the receive window, i.e., the
     most recent in-sequence segment.  For simplicity, the value TS.Recent
     introduced in Section 4.3 is used instead, as using a common value
     for both PAWS and RTTM simplifies the implementation.  As Section 4.3
     explained, TS.Recent differs from the timestamp from the last in-
     sequence segment only in the case of delayed <ACK>s, and therefore by
     less than one window.  Either choice will, therefore, protect against
     sequence number wrap-around.

     PAWS submits all incoming segments to the same test, and therefore
     protects against duplicate <ACK> segments as well as data segments.
     (An alternative non-symmetric algorithm would protect against old
     duplicate <ACK>s: the sender of data would reject incoming <ACK>
     segments whose TSecr values were less than the TSecr saved from the

     last segment whose ACK field advanced the left edge of the send
     window.  This algorithm was deemed to lack economy of mechanism and
     symmetry.)

     TSval timestamps sent on <SYN> and <SYN,ACK> segments are used to
     initialize PAWS.  PAWS protects against old duplicate non-<SYN>
     segments and duplicate <SYN> segments received while there is a
     synchronized connection.  Duplicate <SYN> and <SYN,ACK> segments
     received when there is no connection will be discarded by the normal
     3-way handshake and sequence number checks of TCP.

     [RFC1323] recommended that <RST> segments NOT carry timestamps and
     that they be acceptable regardless of their timestamp.  At that time,
     the thinking was that old duplicate <RST> segments should be
     exceedingly unlikely, and their cleanup function should take
     precedence over timestamps.  More recently, discussions about various
     blind attacks on TCP connections have raised the suggestion that if
     the Timestamps option is present, SEG.TSecr could be used to provide
     stricter acceptance tests for <RST> segments.

     While still under discussion, to enable research into this area it is
     now RECOMMENDED that when generating an <RST>, if the segment causing
     the <RST> to be generated contains a Timestamps option, the <RST>
     should also contain a Timestamps option.  In the <RST> segment,
     SEG.TSecr SHOULD be set to SEG.TSval from the incoming segment and
     SEG.TSval SHOULD be set to zero.  If an <RST> is being generated
     because of a user abort, and Snd.TS.OK is set, then a Timestamps
     option SHOULD be included in the <RST>.  When an <RST> segment is
     received, it MUST NOT be subjected to the PAWS check by verifying an
     acceptable value in SEG.TSval, and information from the Timestamps
     option MUST NOT be used to update connection state information.
     SEG.TSecr MAY be used to provide stricter <RST> acceptance checks.
-/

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
      else if (!st.tsRecentValid || le32 st.tsRecent v) && le32 s.header.seq st.lastAckSent then
        (.accept, { st with tsRecent := v, tsRecentValid := true })
      else (.accept, st)

/-- The sender's timestamp clock (RFC 7323 §5.4): `ticks t` is the number of
ticks at time `t` (ms), and TSval at time `t` is `offset + ticks t` modulo
2^32 (a per-connection offset is allowed, §5.4). -/
structure TsClock where
  ticks : Nat → Nat
  offset : Nat

def TsClock.value (c : TsClock) (t : Nat) : UInt32 := UInt32.ofNat (c.offset + c.ticks t)

/- RFC 7323 §4.1, verbatim:

  (RTT) of virtually every packet acknowledged.  The RTTM mechanism
  requires a Timestamps option in every measured segment, with a TSval
  that is obtained from a (virtual) "timestamp clock".  Values of this
  clock MUST be at least approximately proportional to real time, in
  order to measure actual RTT.
-/

/-- RFC 7323 §4.1: "Values of this clock MUST be at least approximately
proportional to real time". The RFC does not quantify "approximately", so the
tolerance is a parameter below one million parts per million that a statement
using this spec must name. Section 5.4 chooses between one tick per second
and one tick per millisecond: there is a rate of `num / den` ticks per ms
in that range such that, over every interval, the ticks
counted differ from the rate times the elapsed time by at most one tick plus
`tolPpm` parts per million of the ideal count. -/
def TsClockProportional (c : TsClock) (tolPpm : Nat) : Prop :=
  tolPpm < 1000000 ∧
  ∃ num den : Nat, 0 < num ∧ 0 < den ∧ den ≤ 1000 * num ∧ num ≤ den ∧
    ∀ t₁ t₂, t₁ ≤ t₂ →
      let dTicks := c.ticks t₂ - c.ticks t₁
      let dt := t₂ - t₁
      dTicks * den * 1000000 ≤ dt * num * 1000000 + den * 1000000 + tolPpm * dt * num ∧
      dt * num * 1000000 ≤ dTicks * den * 1000000 + den * 1000000 + tolPpm * dt * num

/- RFC 9293 §3.4.2, verbatim:

  For this specification the MSL is taken to be 2 minutes.  This is an
  engineering choice, and may be changed if experience indicates it is
  desirable to do so.  Note that if a TCP endpoint is reinitialized in
-/

/-- MSL, 2 minutes (RFC 9293 §3.4.2: "For this specification the MSL is
taken to be 2 minutes"), in ms. -/
def mslMs : Nat := 2 * 60 * 1000

/- RFC 7323 §5.4, verbatim:

  5.4.  Timestamp Clock

     It is important to understand that the PAWS algorithm does not
     require clock synchronization between the sender and receiver.  The
     sender's timestamp clock is used as a source of monotonic non-
     decreasing values to stamp the segments.  The receiver treats the
     timestamp value as simply a monotonically non-decreasing serial
     number, without any connection to time.  From the receiver's
     viewpoint, the timestamp is acting as a logical extension of the
     high-order bits of the sequence number.

     The receiver algorithm does place some requirements on the frequency
     of the timestamp clock.

     (a)  The timestamp clock must not be "too slow".

          It MUST tick at least once for each 2^31 bytes sent.  In fact,
          in order to be useful to the sender for round-trip timing, the
          clock SHOULD tick at least once per window's worth of data, and
          even with the window extension defined in Section 2.2, 2^31
          bytes must be at least two windows.

          To make this more quantitative, any clock faster than 1 tick/sec
          will reject old duplicate segments for link speeds of ~8 Gbps.
          A 1 ms timestamp clock will work at link speeds up to 8 Tbps
          (8*10^12) bps!

     (b)  The timestamp clock must not be "too fast".

          The recycling time of the timestamp clock MUST be greater than
          MSL seconds.  Since the clock (timestamp) is 32 bits and the
          worst-case MSL is 255 seconds, the maximum acceptable clock
          frequency is one tick every 59 ns.

          However, it is desirable to establish a much longer recycle
          period, in order to handle outdated timestamps on idle
          connections (see Section 5.5), and to relax the MSL requirement
          for preventing sequence number wrap-around.  With a 1 ms
          timestamp clock, the 32-bit timestamp will wrap its sign bit in
          24.8 days.  Thus, it will reject old duplicates on the same
          connection if MSL is 24.8 days or less.  This appears to be a
          very safe figure; an MSL of 24.8 days or longer can probably be
          assumed in the Internet without requiring precise MSL
          enforcement.

     Based upon these considerations, we choose a timestamp clock
     frequency in the range 1 ms to 1 sec per tick.  This range also
     matches the requirements of the RTTM mechanism, which does not need
     much more resolution than the granularity of the retransmit timer,
     e.g., tens or hundreds of milliseconds.

     The PAWS mechanism also puts a strong monotonicity requirement on the
     sender's timestamp clock.  The method of implementation of the
     timestamp clock to meet this requirement depends upon the system
     hardware and software.

     o  Some hosts have a hardware clock that is guaranteed to be
        monotonic between hardware resets.

     o  A clock interrupt may be used to simply increment a binary integer
        by 1 periodically.

     o  The timestamp clock may be derived from a system clock that is
        subject to being abruptly changed by adding a variable offset
        value.  This offset is initialized to zero.  When a new timestamp
        clock value is needed, the offset can be adjusted as necessary to
        make the new value equal to or larger than the previous value
        (which was saved for this purpose).

     o  A random offset may be added to the timestamp clock on a per-
        connection basis.  See [RFC6528], Section 3, on randomizing the
        initial sequence number (ISN).  The same function with a different
        secret key can be used to generate the per-connection timestamp
        offset.
-/

/-- RFC 7323 §4.1 and §5.4: the clock is approximately proportional to real
time (within `tolPpm`); monotonic non-decreasing (§5.4 "a strong monotonicity
requirement on the sender's timestamp clock"); it MUST tick at least once for
each 2^31 bytes sent (`bytesSent t` counts bytes sent by time `t`). Its
actual rate stays between one tick per second and one per millisecond,
allowing one tick for quantization (§5.4), independently of the tolerance.
These sender requirements remain necessary when local receive PAWS is
disabled, because the peer may use PAWS independently.
Its recycling time MUST be greater than MSL (fewer than 2^32 ticks in any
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
  (∀ t₁ t₂, t₁ ≤ t₂ →
    c.ticks t₂ - c.ticks t₁ ≤ t₂ - t₁ + 1 ∧
    t₂ - t₁ ≤ 1000 * (c.ticks t₂ - c.ticks t₁ + 1)) ∧
  bytesSent 0 < 2 ^ 31 ∧
  (∀ t₁ t₂, t₁ ≤ t₂ →
    bytesSent t₂ - bytesSent t₁ < (c.ticks t₂ - c.ticks t₁ + 1) * 2 ^ 31) ∧
  (∀ t₁ t₂, t₁ ≤ t₂ → t₂ - t₁ ≤ mslMs → c.ticks t₂ - c.ticks t₁ < 2 ^ 32)

/-! ## SACK (RFC 2018 §3, §4, §8) -/

/-- The segment that triggered an ACK: its accepted/trimmed data span
(`firstSeq`, `len`), whether it advanced the Acknowledgment Number, its
untrimmed raw data span (`rawFirstSeq`, `rawLen`) for RFC 2883 D-SACK,
whether it was taken into the receive state, the pre-arrival `RCV.NXT`
(`priorRcvNxt`), and whether an ACK was already sent after this arrival
(`alreadyAcked`, RFC 2883 §4 (2)). -/
structure AckTrigger where
  firstSeq : UInt32
  len : Nat
  advancedAck : Bool
  rawFirstSeq : UInt32 := firstSeq
  rawLen : Nat := len
  taken : Bool := true
  priorRcvNxt : UInt32 := firstSeq
  alreadyAcked : Bool := false
deriving DecidableEq, Repr

/-- What the data receiver has when it builds a SACK option: `held x` is
true when octet `x` has been received and is still queued above RCV.NXT,
`trigger` is the newest segment (the one that triggered this ACK), and
`priorHeld x` is true when octet `x` was already queued above RCV.NXT
before the triggering segment arrived (for RFC 2883 §4 duplicate checks). -/
structure SackState where
  held : UInt32 → Bool
  trigger : Option AckTrigger
  priorHeld : UInt32 → Bool := fun _ => false

/- RFC 2018 §4, verbatim:

  * The first SACK block (i.e., the one immediately following the
  kind and length fields in the option) MUST specify the contiguous
  block of data containing the segment which triggered this ACK,
  unless that segment advanced the Acknowledgment Number field in
  the header.  This assures that the ACK with the SACK option
-/

/- RFC 2018 §8, verbatim:

  The data receiver MAY elect not to keep data which it has reported in
  a SACK option.  In this case, the receiver SACK generation is
  additionally qualified:

     * The first SACK block MUST reflect the newest segment.  Even if
     the newest segment is going to be discarded and the receiver has
     already discarded adjacent segments, the first SACK block MUST
     report, at a minimum, the left and right edges of the newest
     segment.
-/

/-- Octet `x` belongs to the newest segment, which did not advance the
Acknowledgment Number. -/
def SackState.newest (st : SackState) (x : UInt32) : Bool :=
  match st.trigger with
  | some tr => !tr.advancedAck && inRange32 tr.firstSeq tr.len x
  | none => false

/- RFC 2018 §8, verbatim:

  The data receiver MAY elect not to keep data which it has reported in
  a SACK option.  In this case, the receiver SACK generation is
  additionally qualified:

     * The first SACK block MUST reflect the newest segment.  Even if
     the newest segment is going to be discarded and the receiver has
     already discarded adjacent segments, the first SACK block MUST
     report, at a minimum, the left and right edges of the newest
     segment.

     * Except for the newest segment, all SACK blocks MUST NOT report
     any old data which is no longer actually held by the receiver.
-/

/-- Octet `x` may be reported: it is held, or it belongs to the newest
segment. RFC 2018 §8 lets the receiver discard queued data, and then: "Even
if the newest segment is going to be discarded ... the first SACK block MUST
report, at a minimum, the left and right edges of the newest segment", and
"Except for the newest segment, all SACK blocks MUST NOT report any old data
which is no longer actually held by the receiver". Without discarding, the
newest segment is held and this is `held`. -/
def SackState.reported (st : SackState) (x : UInt32) : Bool := st.held x || st.newest x

/- RFC 2018 §3, verbatim:

  Each contiguous block of data queued at the data receiver is defined
  in the SACK option by two 32-bit unsigned integers in network byte
  order:

  *    Left Edge of Block

       This is the first sequence number of this block.
-/

/- RFC 2018 §8, verbatim:

  8.  Data Receiver Reneging

     Note that the data receiver is permitted to discard data in its queue
     that has not been acknowledged to the data sender, even if the data
     has already been reported in a SACK option.  Such discarding of
     SACKed packets is discouraged, but may be used if the receiver runs
     out of buffer space.

     The data receiver MAY elect not to keep data which it has reported in
     a SACK option.  In this case, the receiver SACK generation is
     additionally qualified:

        * The first SACK block MUST reflect the newest segment.  Even if
        the newest segment is going to be discarded and the receiver has
        already discarded adjacent segments, the first SACK block MUST
        report, at a minimum, the left and right edges of the newest
        segment.

        * Except for the newest segment, all SACK blocks MUST NOT report
        any old data which is no longer actually held by the receiver.

     Since the data receiver may later discard data reported in a SACK
     option, the sender MUST NOT discard data before it is acknowledged by
     the Acknowledgment Number field in the TCP header.
-/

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

/- RFC 2018 §4, verbatim:

  4.  Generating Sack Options: Data Receiver Behavior

     If the data receiver has received a SACK-Permitted option on the SYN
     for this connection, the data receiver MAY elect to generate SACK
     options as described below.  If the data receiver generates SACK
     options under any circumstance, it SHOULD generate them under all
     permitted circumstances.  If the data receiver has not received a
     SACK-Permitted option for a given connection, it MUST NOT send SACK
     options on that connection.

     If sent at all, SACK options SHOULD be included in all ACKs which do
     not ACK the highest sequence number in the data receiver's queue.  In
     this situation the network has lost or mis-ordered data, such that
     the receiver holds non-contiguous data in its queue.  RFC 1122,
     Section 4.2.2.21, discusses the reasons for the receiver to send ACKs
     in response to additional segments received in this state.  The
     receiver SHOULD send an ACK for every valid segment that arrives
     containing new data, and each of these "duplicate" ACKs SHOULD bear a
     SACK option.

     If the data receiver chooses to send a SACK option, the following
     rules apply:

        * The first SACK block (i.e., the one immediately following the
        kind and length fields in the option) MUST specify the contiguous
        block of data containing the segment which triggered this ACK,
        unless that segment advanced the Acknowledgment Number field in
        the header.  This assures that the ACK with the SACK option
        reflects the most recent change in the data receiver's buffer
        queue.

        * The data receiver SHOULD include as many distinct SACK blocks as
        possible in the SACK option.  Note that the maximum available
        option space may not be sufficient to report all blocks present in
        the receiver's queue.

        * The SACK option SHOULD be filled out by repeating the most
        recently reported SACK blocks (based on first SACK blocks in
        previous SACK options) that are not subsets of a SACK block
        already included in the SACK option being constructed.  This
        assures that in normal operation, any segment remaining part of a
        non-contiguous block of data held by the data receiver is reported
        in at least three successive SACK options, even for large-window
        TCP implementations [RFC1323]).  After the first SACK block, the
        following SACK blocks in the SACK option may be listed in
        arbitrary order.

     It is very important that the SACK option always reports the block
     containing the most recently received segment, because this provides
     the sender with the most up-to-date information about the state of
     the network and the data receiver's queue.
-/

/- RFC 2883 §4, verbatim:

  4. Use of the SACK option for reporting a duplicate segment

     This section specifies the use of SACK blocks when the SACK option is
     used in reporting a duplicate segment.  When D-SACK is used, the
     first block of the SACK option should be a D-SACK block specifying
     the sequence numbers for the duplicate segment that triggers the
     acknowledgement.  If the duplicate segment is part of a larger block
     of non-contiguous data in the receiver's data queue, then the
     following SACK block should be used to specify this larger block.
     Additional SACK blocks can be used to specify additional non-
     contiguous blocks of data, as specified in RFC 2018.

     The guidelines for reporting duplicate segments are summarized below:

     (1) A D-SACK block is only used to report a duplicate contiguous
     sequence of data received by the receiver in the most recent packet.

     (2) Each duplicate contiguous sequence of data received is reported
     in at most one D-SACK block.  (I.e., the receiver sends two identical
     D-SACK blocks in subsequent packets only if the receiver receives two
     duplicate segments.)

     (3) The left edge of the D-SACK block specifies the first sequence
     number of the duplicate contiguous sequence, and the right edge of
     the D-SACK block specifies the sequence number immediately following
     the last sequence in the duplicate contiguous sequence.

     (4) If the D-SACK block reports a duplicate contiguous sequence from
     a (possibly larger) block of data in the receiver's data queue above
     the cumulative acknowledgement, then the second SACK block in that
     SACK option should specify that (possibly larger) block of data.

     (5) Following the SACK blocks described above for reporting duplicate
     segments, additional SACK blocks can be used for reporting additional
     blocks of data, as specified in RFC 2018.
-/

/-- Block `f` is contained within block `b` in 32-bit sequence space. -/
def SackBlock.within (f b : SackBlock) : Bool :=
  decide ((f.left - b.left).toNat + (f.right - f.left).toNat ≤ (b.right - b.left).toNat)

/-- A valid RFC 2883 §4 D-SACK first block: non-empty, not already reported on
an earlier ACK after the same triggering arrival (RFC 2883 §4 (2)), contained
within the untrimmed data span of the duplicate segment that triggered the ACK,
and reporting only genuinely duplicate octets — either at or below the
cumulative acknowledgment number `ack` where every octet was already received
before this segment arrived (`lt32 y tr.priorRcvNxt` or `st.priorHeld y`), or
above `ack` for data already held before the triggering arrival and reported in
an out-of-order block (whose full contiguous block RFC 2883 §4 (4) reports in
the second SACK block). -/
def DsackBlockOk (st : SackState) (ack : UInt32) (b : SackBlock) : Prop :=
  match st.trigger with
  | none => False
  | some tr =>
      tr.alreadyAcked = false ∧
      lt32 b.left b.right = true ∧
      (∀ y, inRange32 b.left (b.right - b.left).toNat y = true →
        inRange32 tr.rawFirstSeq tr.rawLen y = true) ∧
      ((le32 b.right ack = true ∧
          ∀ y, inRange32 b.left (b.right - b.left).toNat y = true →
            lt32 y tr.priorRcvNxt = true ∨ st.priorHeld y = true) ∨
        (lt32 ack b.left = true ∧
          ∀ y, inRange32 b.left (b.right - b.left).toNat y = true →
            st.priorHeld y = true ∧ st.reported y = true))

/-- The blocks of one SACK option (RFC 2018 §4, §8; RFC 2883 §4):
* Standard RFC 2018 SACK: every block meets `SackBlockOk`, and the first
  specifies the contiguous block containing the triggering segment unless it
  advanced the Acknowledgment Number (§4, §8).
* RFC 2883 D-SACK: the first block is a D-SACK block (`DsackBlockOk`)
  reporting the duplicate sequence of the triggering segment, every
  subsequent block meets `SackBlockOk`, and if the D-SACK block lies above
  `ack`, the second block covers it (RFC 2883 §4 (4)). -/
def SackOptionOk (st : SackState) (ack : UInt32) : List SackBlock → Prop
  | [] => False
  | first :: rest =>
      (SackBlockOk st ack first ∧ (∀ b ∈ rest, SackBlockOk st ack b) ∧
        match st.trigger with
        | some tr =>
            tr.advancedAck = false →
            ∀ y, inRange32 tr.firstSeq tr.len y = true → le32 ack y = true →
              inRange32 first.left (first.right - first.left).toNat y = true
        | none => True) ∨
      (DsackBlockOk st ack first ∧ (∀ b ∈ rest, SackBlockOk st ack b) ∧
        (lt32 ack first.left = true →
          match rest with
          | second :: _ => SackBlock.within first second = true
          | [] => False))

/-! ## ECN (RFC 3168 §6.1) -/

/-- An ECN-setup SYN: a SYN without ACK, with ECE and CWR set; an ECN-setup
<SYN,ACK>: ECE set and CWR clear (RFC 3168 §6.1.1). Every other SYN or
<SYN,ACK> is non-ECN-setup. -/
def Segment.isEcnSetupSyn (s : Segment) : Bool :=
  s.isInitialSyn && s.header.flags.ece && s.header.flags.cwr

def Segment.isEcnSetupSynAck (s : Segment) : Bool :=
  s.isSynAck && s.header.flags.ece && !s.header.flags.cwr

/- RFC 3168 §6.1.1, verbatim:

  the responding host as Host B.  We call a SYN packet with the ECE and
  CWR flags set an "ECN-setup SYN packet", and we call a SYN packet
  with at least one of the ECE and CWR flags not set a "non-ECN-setup
  SYN packet".  Similarly, we call a SYN-ACK packet with only the ECE
  flag set but the CWR flag not set an "ECN-setup SYN-ACK packet", and
  we call a SYN-ACK packet with any other configuration of the ECE and
  CWR flags a "non-ECN-setup SYN-ACK packet".
-/

def Segment.isEcnSetup (s : Segment) : Bool := s.isEcnSetupSyn || s.isEcnSetupSynAck

/- RFC 3168 §6.1.1, verbatim:

  the responding host as Host B.  We call a SYN packet with the ECE and
  CWR flags set an "ECN-setup SYN packet", and we call a SYN packet
  with at least one of the ECE and CWR flags not set a "non-ECN-setup
  SYN packet".  Similarly, we call a SYN-ACK packet with only the ECE
  flag set but the CWR flag not set an "ECN-setup SYN-ACK packet", and
  we call a SYN-ACK packet with any other configuration of the ECE and
  CWR flags a "non-ECN-setup SYN-ACK packet".
-/

/-- A SYN or <SYN,ACK> that is not ECN-setup. -/
def Segment.isNonEcnSetup (s : Segment) : Bool := s.isSyn && !s.isEcnSetup


end TcpProtoSpec
