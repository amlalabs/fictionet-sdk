import TcpProtoSpec.Core.TsEcnState

namespace TcpProtoSpec

/-! ## Receiving rules -/

/- RFC 9293 §3.10.7.4, verbatim:

  o  If the SYN bit is set in these synchronized states, it may
     be either a legitimate new connection attempt (e.g., in the
     case of TIME-WAIT), an error where the connection should be
     reset, or the result of an attack attempt, as described in
     RFC 5961 [9].  For the TIME-WAIT state, new connections can
     be accepted if the Timestamp Option is used and meets
     expectations (per [40]).  For all other cases, RFC 5961
     provides a mitigation with applicability to some situations,
     though there are also alternatives that offer cryptographic
     protection (see Section 7).  RFC 5961 recommends that in
     these synchronized states, if the SYN bit is set,
     irrespective of the sequence number, TCP endpoints MUST send
     a "challenge ACK" to the remote peer:

     <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

  o  After sending the acknowledgment, TCP implementations MUST
     drop the unacceptable segment and stop processing further.
     Note that RFC 5961 and Errata ID 4772 [99] contain
     additional ACK throttling notes for an implementation.

  o  For implementations that do not follow RFC 5961, the
     original behavior described in RFC 793 follows in this
     paragraph.  If the SYN is in the window it is an error: send
     a reset, any outstanding RECEIVEs and SEND should receive
     "reset" responses, all segment queues should be flushed, the
     user should also receive an unsolicited general "connection
     reset" signal, enter the CLOSED state, delete the TCB, and
     return.

  o  If the SYN is not in the window, this step would not be
     reached and an ACK would have been sent in the first step
     (sequence number check).
-/

/-- RFC 9293 §3.10.7.4, first and fourth checks: the SYN of an arriving
segment occupies its first sequence position, and it reaches the fourth
check only when that position is in the current receive window or in the
unconsumed part of a window this side announced (RFC 7323 §2.4 rule 1,
as `InWindowOk`). "If the SYN is not in the window, this step would not be
reached": the first check trims it off with the old part of the segment. -/
def synInWindow (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  inRange32 x.d.rcvNxt x.d.rcvWnd x.seg.header.seq ||
    (sentAcks a p).any fun w =>
      match remainingWindow x.d.rcvNxt w with
      | some r => inRange32 r.1 r.2 x.seg.header.seq
      | none => false

/- RFC 5961 §7, verbatim:

  7.  ACK Throttling

     In order to alleviate multiple RSTs/SYNs from triggering multiple
     challenge ACKs, an ACK throttling mechanism is suggested as follows:

     1) The system administrator can configure the number of challenge
        ACKs that can be sent out in a given interval.  For example, in
        any 5 second window, no more than 10 challenge ACKs should be
        sent.

     2) The values for both the time and number of ACKs SHOULD be tunable
        by the system administrator to accommodate different perceived
        levels of threat and/or system resources.

     It should be noted that these numbers are empirical in nature and
     have been obtained from the RST throttling mechanisms existing in
     some implementations.  Also, note that no timer is needed to
     implement the above mechanism, instead a timestamp and a counter can
     be used.

     An implementation SHOULD include an ACK throttling mechanism to be
     conservative.  While we have not encountered a case where the lack of
     ACK throttling can be exploited, as a fail-safe mechanism we
     recommend its use.  An implementation may take an excessive number of
     invocations of the throttling mechanism as an indication that network
     conditions are unusual or hostile.

     An administrator who is more concerned about protecting his bandwidth
     and CPU utilization may set smaller ACK throttling values whereas an
     administrator who is more interested in faster cleanup of stale
     connections (i.e., concerned about excess TCP state) may decide to
     set a higher value thus allowing more RST's to be processed in any
     given time period.

     The time limit SHOULD be tunable to help timeout brute force attacks
     faster than a potential legitimate flood of RSTs.
-/

/-- RFC 5961 §7 and RFC 9293 §3.10.7.4, second and fourth checks ("contain
additional considerations for ACK throttling in an implementation"): a challenge ACK is sent, or, on a stack
with the ACK throttling mechanism ("An implementation SHOULD include an ACK
throttling mechanism", RFC 5961 §7), withheld when the arrival's decision
says the mechanism withheld it (`throttled`), and the segment is dropped
either way. The mechanism is "the number of challenge ACKs that can be sent
out in a given interval" (RFC 5961 §7 item 1): a challenge ACK is withheld
only once that number went out in the interval, which the endpoint rule
`ChallengeThrottleOk` states over the log. A throttled challenge is the
silent drop. -/
def ChallengeOk (cfg : LocalConfig) (throttled : Bool) (act : RxAction) : Prop :=
  act = .replyAck ∨ (cfg.ackThrottle = true ∧ throttled = true ∧ act = .dropSilent)

/- RFC 9293 §3.10.7.4, verbatim:

  Fifth, check the ACK field:

  -  if the ACK bit is off, drop the segment and return

  -  if the ACK bit is on,

     o  RFC 5961 [9], Section 5 describes a potential blind data
        injection attack, and mitigation that implementations MAY
        choose to include (MAY-12).  TCP stacks that implement RFC
        5961 MUST add an input check that the ACK value is
        acceptable only if it is in the range of ((SND.UNA -
        MAX.SND.WND) =< SEG.ACK =< SND.NXT).  All incoming segments
        whose ACK value doesn't satisfy the above condition MUST be
        discarded and an ACK sent back.  The new state variable
        MAX.SND.WND is defined as the largest window that the local
        sender has ever received from its peer (subject to window
        scaling) or may be hard-coded to a maximum permissible
        window value.  When the ACK value is acceptable, the per-
        state processing below applies:

     o  SYN-RECEIVED STATE

        +  If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED
           state and continue processing with the variables below
           set to:

              SND.WND <- SEG.WND

              SND.WL1 <- SEG.SEQ

              SND.WL2 <- SEG.ACK

        +  If the segment acknowledgment is not acceptable, form a
           reset segment

              <SEQ=SEG.ACK><CTL=RST>

        +  and send it.

     o  ESTABLISHED STATE

        +  If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <-
           SEG.ACK.  Any segments on the retransmission queue that
           are thereby entirely acknowledged are removed.  Users
           should receive positive acknowledgments for buffers that
           have been SENT and fully acknowledged (i.e., SEND buffer
           should be returned with "ok" response).  If the ACK is a
           duplicate (SEG.ACK =< SND.UNA), it can be ignored.  If
           the ACK acks something not yet sent (SEG.ACK > SND.NXT),
           then send an ACK, drop the segment, and return.

        +  If SND.UNA =< SEG.ACK =< SND.NXT, the send window should
           be updated.  If (SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ
           and SND.WL2 =< SEG.ACK)), set SND.WND <- SEG.WND, set
           SND.WL1 <- SEG.SEQ, and set SND.WL2 <- SEG.ACK.
-/

/- RFC 5961 §5.2, verbatim:

  5.2.  Mitigation

     All TCP stacks MAY implement the following mitigation.  TCP stacks
     that implement this mitigation MUST add an additional input check to
     any incoming segment.  The ACK value is considered acceptable only if
     it is in the range of ((SND.UNA - MAX.SND.WND) <= SEG.ACK <=
     SND.NXT).  All incoming segments whose ACK value doesn't satisfy the
     above condition MUST be discarded and an ACK sent back.  It needs to
     be noted that RFC 793 on page 72 (fifth check) says: "If the ACK is a
     duplicate (SEG.ACK < SND.UNA), it can be ignored.  If the ACK
     acknowledges something not yet sent (SEG.ACK > SND.NXT) then send an
     ACK, drop the segment, and return".  The "ignored" above implies that
     the processing of the incoming data segment continues, which means
     the ACK value is treated as acceptable.  This mitigation makes the
     ACK check more stringent since any ACK < SND.UNA wouldn't be
     accepted, instead only ACKs that are in the range ((SND.UNA -
     MAX.SND.WND) <= SEG.ACK <= SND.NXT) get through.

     A new state variable MAX.SND.WND is defined as the largest window
     that the local sender has ever received from its peer.  This window
     may be scaled to a value larger than 65,535 bytes ([RFC1323]).  This
     small check will reduce the vulnerability to an attacker guessing a

     valid sequence number, since, not only one must guess the in-window
     sequence number, but also guess a proper ACK value within a scoped
     range.  This mitigation reduces, but does not eliminate, the ability
     to generate false segments.  It does however reduce the probability
     that invalid data will be injected.

     Implementations can also chose to hard code the MAX.SND.WND value to
     the maximum permissible window size, i.e., 65535 in the absence of
     window scaling.  In the presence of the window scaling option, the
     value becomes (MAX.SND.WND << Snd.Wind.Scale).

     This mitigation also helps in improving robustness on accepting
     spoofed FIN segments (FIN attacks).  Among other things, this
     mitigation requires that the attacker also needs to get the
     acknowledgment number to fall in the range mentioned above in order
     to successfully spoof a FIN segment leading to the closure of the
     connection.  Thus, this mitigation greatly improves the robustness to
     spoofed FIN segments.

     Note that the above mitigation may cause a non-amplification ACK
     exchange.  This concern is discussed in Section 10.
-/

/- RFC 1982 §3.2, verbatim:

  Note that there are some pairs of values s1 and s2 for which s1 is
  not equal to s2, but for which s1 is neither greater than, nor less
  than, s2.  An attempt to use these ordering operators on such pairs
  of values produces an undefined result.
-/

/-- RFC 9293 §3.10.7.4, fifth check: classify an ACK in sequence space.
Each comparison uses its own wire endpoint. Lifting the ACK relative to
SND.UNA before comparing it with SND.NXT changes the answer near the
half-space boundary, even when the outstanding flight is small. An ACK is
accepted in ESTABLISHED and later states only when `SEG.ACK ≤ SND.NXT` in
the defined serial half-space (`le32 ack nxt = true`), rejecting both
`SEG.ACK > SND.NXT` and the undefined antipode `SND.NXT + 2^31` (RFC 1982
§3.2). -/
def ackAction (mitigation synReceived : Bool) (una nxt : UInt32) (maxWindow : Nat)
    (ack : UInt32) : RxAction :=
  if mitigation = true ∧
      ¬(le32 (una - UInt32.ofNat maxWindow) ack = true ∧ le32 ack nxt = true) then
    .replyAck
  else if synReceived = true then
    if lt32 una ack = true ∧ le32 ack nxt = true then .process else .replyRst
  else if !le32 ack nxt then .replyAck
  else .process

/- RFC 9293 §3.10.7.4, verbatim:

  Second, check the RST bit:

  -  RFC 5961 [9], Section 3 describes a potential blind reset
     attack and optional mitigation approach.  This does not provide
     a cryptographic protection (e.g., as in IPsec or TCP-AO) but
     can be applicable in situations described in RFC 5961.  For
     stacks implementing the protection described in RFC 5961, the
     three checks below apply; otherwise, processing for these
     states is indicated further below.

     1)  If the RST bit is set and the sequence number is outside
         the current receive window, silently drop the segment.

     2)  If the RST bit is set and the sequence number exactly
         matches the next expected sequence number (RCV.NXT), then
         TCP endpoints MUST reset the connection in the manner
         prescribed below according to the connection state.

     3)  If the RST bit is set and the sequence number does not
         exactly match the next expected sequence value, yet is
         within the current receive window, TCP endpoints MUST send
         an acknowledgment (challenge ACK):

         <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

         After sending the challenge ACK, TCP endpoints MUST drop
         the unacceptable segment and stop processing the incoming
         packet further.  Note that RFC 5961 and Errata ID 4772 [99]
         contain additional considerations for ACK throttling in an
         implementation.

  -  SYN-RECEIVED STATE

     o  If the RST bit is set,

        +  If this connection was initiated with a passive OPEN
           (i.e., came from the LISTEN state), then return this
           connection to LISTEN state and return.  The user need not
           be informed.  If this connection was initiated with an
           active OPEN (i.e., came from SYN-SENT state), then the
           connection was refused; signal the user "connection
           refused".  In either case, the retransmission queue
           should be flushed.  And in the active OPEN case, enter
           the CLOSED state and delete the TCB, and return.

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

  -  CLOSE-WAIT STATE

     o  If the RST bit is set, then any outstanding RECEIVEs and
        SEND should receive "reset" responses.  All segment queues
        should be flushed.  Users should also receive an unsolicited
        general "connection reset" signal.  Enter the CLOSED state,
        delete the TCB, and return.

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  If the RST bit is set, then enter the CLOSED state, delete
        the TCB, and return.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  Fourth, check the SYN bit:

  -  SYN-RECEIVED STATE

     o  If the connection was initiated with a passive OPEN, then
        return this connection to the LISTEN state and return.
        Otherwise, handle per the directions for synchronized states
        below.

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

  -  CLOSE-WAIT STATE

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  If the SYN bit is set in these synchronized states, it may
        be either a legitimate new connection attempt (e.g., in the
        case of TIME-WAIT), an error where the connection should be
        reset, or the result of an attack attempt, as described in
        RFC 5961 [9].  For the TIME-WAIT state, new connections can
        be accepted if the Timestamp Option is used and meets
        expectations (per [40]).  For all other cases, RFC 5961
        provides a mitigation with applicability to some situations,
        though there are also alternatives that offer cryptographic
        protection (see Section 7).  RFC 5961 recommends that in
        these synchronized states, if the SYN bit is set,
        irrespective of the sequence number, TCP endpoints MUST send
        a "challenge ACK" to the remote peer:

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

     o  After sending the acknowledgment, TCP implementations MUST
        drop the unacceptable segment and stop processing further.
        Note that RFC 5961 and Errata ID 4772 [99] contain
        additional ACK throttling notes for an implementation.

     o  For implementations that do not follow RFC 5961, the
        original behavior described in RFC 793 follows in this
        paragraph.  If the SYN is in the window it is an error: send
        a reset, any outstanding RECEIVEs and SEND should receive
        "reset" responses, all segment queues should be flushed, the
        user should also receive an unsolicited general "connection
        reset" signal, enter the CLOSED state, delete the TCB, and
        return.

     o  If the SYN is not in the window, this step would not be
        reached and an ACK would have been sent in the first step
        (sequence number check).
-/

/- RFC 5961 §3.2, verbatim:

  3.2.  Mitigation

     [RFC0793] currently requires handling of a segment with the RST bit
     when in a synchronized state to be processed as follows:

     1) If the RST bit is set and the sequence number is outside the
        current receive window (SEG.SEQ <= RCV.NXT || SEG.SEQ > RCV.NXT+
        RCV.WND), silently drop the segment.

     2) If the RST bit is set and the sequence number is acceptable, i.e.,
        (RCV.NXT <= SEG.SEQ < RCV.NXT+RCV.WND), then reset the connection.

     Instead, implementations SHOULD implement the following steps in
     place of those specified in [RFC0793] (as listed above).

     1) If the RST bit is set and the sequence number is outside the
        current receive window, silently drop the segment.

     2) If the RST bit is set and the sequence number exactly matches the
        next expected sequence number (RCV.NXT), then TCP MUST reset the
        connection.

     3) If the RST bit is set and the sequence number does not exactly
        match the next expected sequence value, yet is within the current
        receive window (RCV.NXT < SEG.SEQ < RCV.NXT+RCV.WND), TCP MUST
        send an acknowledgment (challenge ACK):

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

        After sending the challenge ACK, TCP MUST drop the unacceptable
        segment and stop processing the incoming packet further.  Further
        segments destined to this connection will be processed as normal.

     The modified RST segment processing would thus become:

     In all states except SYN-SENT, all reset (RST) segments are validated
     by checking their SEQ-fields [sequence numbers].  A reset is valid if
     its sequence number exactly matches the next expected sequence
     number.  If the RST arrives and its sequence number field does NOT
     match the next expected sequence number but is within the window,
     then the receiver should generate an ACK.  In all other cases, where
     the SEQ-field does not match and is outside the window, the receiver
     MUST silently discard the segment.

     In the SYN-SENT state (a RST received in response to an initial SYN),
     the RST is acceptable if the ACK field acknowledges the SYN.  In all
     other cases the receiver MUST silently discard the segment.

     With the above slight change to the TCP state machine, it becomes
     much harder for an attacker to generate an acceptable reset segment.

     In cases where the remote peer did generate a RST, but it fails to
     meet the above criteria (the RST sequence number was within the
     window but NOT the exact expected sequence number), when the
     challenge ACK is sent back, it will no longer have the transmission
     control block (TCB) related to this connection and hence as per
     [RFC0793], the remote peer will send a second RST back.  The sequence
     number of the second RST is derived from the acknowledgment number of
     the incoming ACK.  This second RST, if it reaches the sender, will
     cause the connection to be aborted since the sequence number would
     now be an exact match.

     A valid RST received out of order would still generate a challenge
     ACK in response.  If this RST happens to be a genuine one, the other
     end would send an RST with an exact sequence number match that would
     cause the connection to be dropped.

     Note that the above mitigation may cause a non-amplification ACK
     exchange.  This concern is discussed in Section 10.
-/

/- RFC 5961 §4.2, verbatim:

  4.2.  Mitigation

     [RFC0793] currently requires handling of a segment with the SYN bit
     set in the synchronized state to be as follows:

     1) If the SYN bit is set and the sequence number is outside the
        expected window, send an ACK back to the sender.

     2) If the SYN bit is set and the sequence number is acceptable, i.e.,
        (RCV.NXT <= SEG.SEQ < RCV.NXT+RCV.WND), then send a RST segment to
        the sender.

     Instead, the handling of the SYN in the synchronized state SHOULD be
     performed as follows:

     1) If the SYN bit is set, irrespective of the sequence number, TCP
        MUST send an ACK (also referred to as challenge ACK) to the remote
        peer:

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

        After sending the acknowledgment, TCP MUST drop the unacceptable
        segment and stop processing further.

     By sending an ACK, the remote peer is challenged to confirm the loss
     of the previous connection and the request to start a new connection.
     A legitimate peer, after restart, would not have a TCB in the
     synchronized state.  Thus, when the ACK arrives, the peer should send
     a RST segment back with the sequence number derived from the ACK
     field that caused the RST.

     This RST will confirm that the remote peer has indeed closed the
     previous connection.  Upon receipt of a valid RST, the local TCP
     endpoint MUST terminate its connection.  The local TCP endpoint
     should then rely on SYN retransmission from the remote end to
     re-establish the connection.

     A spoofed SYN, on the other hand, will then have generated an
     additional ACK that the peer will discard as a duplicate ACK and will
     not affect the established connection.

     Note that this mitigation does leave one corner case un-handled,
     which will prevent the reset of a connection when it should be reset
     (i.e., it is a non-spoofed SYN wherein a peer really did restart).
     This problem occurs when the restarting host chooses the exact same
     IP address and port number that it was using prior to its restart.
     By chance, the restarted host must also choose an initial sequence
     number of exactly (RCV.NXT - 1) of the remote peer that is still in
     the established state.  Such a case would cause the receiver to
     generate a "challenge" ACK as described above.  But since the ACK
     would be within the outgoing connections window, the inbound ACK
     would be acceptable, and the sender of the SYN will do nothing with
     the response ACK.  This sequence will continue as the SYN sender
     continually times out and retransmits the SYN until such time as the
     connection attempt fails.

     This corner case is a result of the [RFC0793] specification and is
     not introduced by these new requirements.

     Note that the above mitigation may cause a non-amplification ACK
     exchange.  This concern is discussed in Section 10.
-/

/- RFC 7323 §2.4, verbatim:

   1)  The receiver MUST honor, as in window, any segment that would
       have been in window for any <ACK> sent by the receiver.
-/

/- RFC 9293 §3.10.7.4 (Second, check the RST bit), verbatim:

   3)  If the RST bit is set and the sequence number does not
       exactly match the next expected sequence value, yet is
       within the current receive window, TCP endpoints MUST send
       an acknowledgment (challenge ACK):

       <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>
-/

/-- The effective receive window at an arrival `x` after log `p`: at least
`x.d.rcvWnd` and at least the remaining width at `x.d.rcvNxt` of every
previously announced `<ACK>` window in `sentAcks a p` (RFC 7323 §2.4 rule 1;
RFC 5961 §3.2). Prevents declaring a narrower `x.d.rcvWnd` at arrival to
evade RFC 5961's in-window challenge ACK requirement. -/
def effectiveRcvWnd (a : Agreed) (p : List Event) (x : Rx) : Nat :=
  (sentAcks a p).foldl (fun w sa =>
    match remainingWindow x.d.rcvNxt sa with
    | some r => if r.1 == x.d.rcvNxt then max w r.2 else w
    | none => w) x.d.rcvWnd

/-- How far below SND.UNA the RFC 5961 ACK check reaches (§3.10.7.4 fifth
check): MAX.SND.WND, or the configured cap in its place; with
`boundAckByAcknowledged`, at most the octets acknowledged after the SYN, so
the check never accepts an ACK of an octet before the first one sent. This
holds once our SYN is acknowledged, and also before that if a CLOSE in
SYN-RECEIVED has sent the FIN (§3.10.4), where the check starts at
`ackCheckUna`. -/
def ackReach (cfg : LocalConfig) (a : Agreed) (p : List Event) : Nat :=
  let st := sndState a p
  let maxWnd := cfg.maxSndWndCap.getD st.maxWnd
  if cfg.boundAckByAcknowledged && (st.synAcked || phase a p == .synchronized) then
    min maxWnd (ackedStreamOffset a p)
  else maxWnd

/-- SND.UNA as the ACK check reads it. A CLOSE in SYN-RECEIVED sends the FIN
before our SYN is acknowledged (§3.10.4). The peer's end of this connection
has had our SYN, so none of its ACKs is for less than the SYN: with
`boundAckByAcknowledged` the check then starts at the number after our SYN.
SYN-RECEIVED asks SND.UNA < SEG.ACK itself, and answers with a reset. -/
def ackCheckUna (cfg : LocalConfig) (a : Agreed) (p : List Event) : UInt32 :=
  let st := sndState a p
  if cfg.boundAckByAcknowledged && !st.synAcked && phase a p == .synchronized then st.una + 1 else st.una

/-- Whether a SYN-RECEIVED connection that a reset, a SYN or the R2 timeout
ends goes back (§3.10.7.4: "If this connection was initiated with a passive
OPEN (i.e., came from the LISTEN state), then return this connection to
LISTEN state"): opened passively and the user has not called CLOSE (§3.10.4,
SYN-RECEIVED: the FIN is queued), or reopened from TIME-WAIT, which goes back
to TIME-WAIT whatever the user did (§3.6.1 MAY-2 condition (2): "returns to
TIME-WAIT state if the SYN turns out to be an old duplicate"). After CLOSE
the user has let the connection go and no one is left to take one on the
port, so it is ended as an actively opened one. -/
def relistens (a : Agreed) (p : List Event) : Bool :=
  phase a p == .synReceived && passiveOpen p && (!closeRequestedIn p || reopenedLog p)

/- RFC 7323 §5.2, verbatim:

  option SHOULD be included in the <RST>.  When an <RST> segment is
  received, it MUST NOT be subjected to the PAWS check by verifying an
  acceptable value in SEG.TSval, and information from the Timestamps
  option MUST NOT be used to update connection state information.
  SEG.TSecr MAY be used to provide stricter <RST> acceptance checks.
-/

/-- RFC 7323 §5.2 permits stricter RST acceptance using TSecr. This
locally fixed policy depends only on timestamps actually sent and the
selected incoming echo. A segment without TSopt has no echo to check.
`RecvOk` binds the selected echo to an option in this RST. Section 3.2
requires ignoring an unnegotiated TSopt, except for a solicited echo while
in SYN-SENT after sending a TSopt-bearing SYN (§5.2). -/
def rstEchoAccepted (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Bool :=
  let solicited := phase a p == .synSent &&
    (ourSyns p).any (fun s => s.isInitialSyn && !s.tsValues.isEmpty)
  if !tsOkNow a p && !solicited then true
  else
    match x.d.rstEcho with
    | none => true
    | some echo => cfg.rstEchoCheck ((txs p).flatMap fun t => t.seg.tsValues.map (·.1)) echo

/- RFC 9293 §3.10.7.3, verbatim:

  3.10.7.3.  SYN-SENT STATE

     If the state is SYN-SENT, then

        First, check the ACK bit:

        -  If the ACK bit is set,

           o  If SEG.ACK =< ISS or SEG.ACK > SND.NXT, send a reset (unless
              the RST bit is set, if so drop the segment and return)

                 <SEQ=SEG.ACK><CTL=RST>

           o  and discard the segment.  Return.

           o  If SND.UNA < SEG.ACK =< SND.NXT, then the ACK is acceptable.
              Some deployed TCP code has used the check SEG.ACK == SND.NXT
              (using "==" rather than "=<"), but this is not appropriate
              when the stack is capable of sending data on the SYN because
              the TCP peer may not accept and acknowledge all of the data
              on the SYN.

        Second, check the RST bit:

        -  If the RST bit is set,

           o  A potential blind reset attack is described in RFC 5961 [9].
              The mitigation described in that document has specific
              applicability explained therein, and is not a substitute for
              cryptographic protection (e.g., IPsec or TCP-AO).  A TCP
              implementation that supports the mitigation described in RFC
              5961 SHOULD first check that the sequence number exactly
              matches RCV.NXT prior to executing the action in the next
              paragraph.

           o  If the ACK was acceptable, then signal to the user "error:
              connection reset", drop the segment, enter CLOSED state,
              delete TCB, and return.  Otherwise (no ACK), drop the
              segment and return.

        Third, check the security:

        -  If the security/compartment in the segment does not exactly
           match the security/compartment in the TCB, send a reset:

           o  If there is an ACK,

                 <SEQ=SEG.ACK><CTL=RST>

           o  Otherwise,

                 <SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>

        -  If a reset was sent, discard the segment and return.

        Fourth, check the SYN bit:

        -  This step should be reached only if the ACK is ok, or there is
           no ACK, and the segment did not contain a RST.

        -  If the SYN bit is on and the security/compartment is
           acceptable, then RCV.NXT is set to SEG.SEQ+1, IRS is set to
           SEG.SEQ.  SND.UNA should be advanced to equal SEG.ACK (if there
           is an ACK), and any segments on the retransmission queue that
           are thereby acknowledged should be removed.

        -  If SND.UNA > ISS (our SYN has been ACKed), change the
           connection state to ESTABLISHED, form an ACK segment

              <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

        -  and send it.  Data or controls that were queued for
           transmission MAY be included.  Some TCP implementations
           suppress sending this segment when the received segment
           contains data that will anyways generate an acknowledgment in
           the later processing steps, saving this extra acknowledgment of
           the SYN from being sent.  If there are other controls or text
           in the segment, then continue processing at the sixth step
           under Section 3.10.7.4 where the URG bit is checked; otherwise,
           return.

        -  Otherwise, enter SYN-RECEIVED, form a SYN,ACK segment

              <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>

        -  and send it.  Set the variables:

              SND.WND <- SEG.WND

              SND.WL1 <- SEG.SEQ

              SND.WL2 <- SEG.ACK

           If there are other controls or text in the segment, queue them
           for processing after the ESTABLISHED state has been reached,
           return.

        -  Note that it is legal to send and receive application data on
           SYN segments (this is the "text in the segment" mentioned
           above).  There has been significant misinformation and
           misunderstanding of this topic historically.  Some firewalls
           and security devices consider this suspicious.  However, the
           capability was used in T/TCP [21] and is used in TCP Fast Open
           (TFO) [48], so is important for implementations and network
           devices to permit.

        Fifth, if neither of the SYN or RST bits is set, then drop the
        segment and return.
-/

/- RFC 9293 §3.10.7.4, verbatim:

  First, check sequence number:

  -  SYN-RECEIVED STATE

  -  ESTABLISHED STATE

  -  FIN-WAIT-1 STATE

  -  FIN-WAIT-2 STATE

  -  CLOSE-WAIT STATE

  -  CLOSING STATE

  -  LAST-ACK STATE

  -  TIME-WAIT STATE

     o  Segments are processed in sequence.  Initial tests on
        arrival are used to discard old duplicates, but further
        processing is done in SEG.SEQ order.  If a segment's
        contents straddle the boundary between old and new, only the
        new parts are processed.

     o  In general, the processing of received segments MUST be
        implemented to aggregate ACK segments whenever possible
        (MUST-58).  For example, if the TCP endpoint is processing a
        series of queued segments, it MUST process them all before
        sending any ACK segments (MUST-59).

     o  There are four cases for the acceptability test for an
        incoming segment:

        +=========+=========+======================================+
        | Segment | Receive | Test                                 |
        | Length  | Window  |                                      |
        +=========+=========+======================================+
        | 0       | 0       | SEG.SEQ = RCV.NXT                    |
        +---------+---------+--------------------------------------+
        | 0       | >0      | RCV.NXT =< SEG.SEQ <                 |
        |         |         | RCV.NXT+RCV.WND                      |
        +---------+---------+--------------------------------------+
        | >0      | 0       | not acceptable                       |
        +---------+---------+--------------------------------------+
        | >0      | >0      | RCV.NXT =< SEG.SEQ <                 |
        |         |         | RCV.NXT+RCV.WND                      |
        |         |         |                                      |
        |         |         | or                                   |
        |         |         |                                      |
        |         |         | RCV.NXT =< SEG.SEQ+SEG.LEN-1         |
        |         |         | < RCV.NXT+RCV.WND                    |
        +---------+---------+--------------------------------------+

                    Table 6: Segment Acceptability Tests

     o  In implementing sequence number validation as described
        here, please note Appendix A.2.

     o  If the RCV.WND is zero, no segments will be acceptable, but
        special allowance should be made to accept valid ACKs, URGs,
        and RSTs.

     o  If an incoming segment is not acceptable, an acknowledgment
        should be sent in reply (unless the RST bit is set, if so
        drop the segment and return):

        <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>

     o  After sending the acknowledgment, drop the unacceptable
        segment and return.

     o  Note that for the TIME-WAIT state, there is an improved
        algorithm described in [40] for handling incoming SYN
        segments that utilizes timestamps rather than relying on the
        sequence number check described here.  When the improved
        algorithm is implemented, the logic above is not applicable
        for incoming SYN segments with Timestamp Options, received
        on a connection in the TIME-WAIT state.

     o  In the following it is assumed that the segment is the
        idealized segment that begins at RCV.NXT and does not exceed
        the window.  One could tailor actual segments to fit this
        assumption by trimming off any portions that lie outside the
        window (including SYN and FIN) and only processing further
        if the segment then begins at RCV.NXT.  Segments with higher
        beginning sequence numbers SHOULD be held for later
        processing (SHLD-31).
-/

/- RFC 9293 §3.6.1, verbatim:

  When a connection is closed actively, it MUST linger in the TIME-WAIT
  state for a time 2xMSL (Maximum Segment Lifetime) (MUST-13).
  However, it MAY accept a new SYN from the remote TCP endpoint to
  reopen the connection directly from TIME-WAIT state (MAY-2), if it:

  (1)  assigns its initial sequence number for the new connection to be
       larger than the largest sequence number it used on the previous
       connection incarnation, and

  (2)  returns to TIME-WAIT state if the SYN turns out to be an old
       duplicate.

  When the TCP Timestamp Options are available, an improved algorithm
  is described in [40] in order to support higher connection
  establishment rates.  This algorithm for reducing TIME-WAIT is a Best
  Current Practice that SHOULD be implemented since Timestamp Options
  are commonly used, and using them to reduce TIME-WAIT provides
  benefits for busy Internet servers (SHLD-4).
-/


end TcpProtoSpec
