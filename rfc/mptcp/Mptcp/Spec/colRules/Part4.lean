import Mptcp.Spec.colRules.Part3

section

namespace MptcpSpec

/- RFC 8684 §3.3.3, verbatim:

   A connection is considered closed once both hosts' DATA_FINs have
   been acknowledged by DATA_ACKs.
-/
/-- What has happened on a connection that bears on whether it is closed. -/
structure CloseView where
  /-- This host's DATA_FIN has been acknowledged by a DATA_ACK. -/
  ownDataFinAcked : Bool
  /-- The peer's DATA_FIN has been acknowledged by this host's DATA_ACK. -/
  peerDataFinAcked : Bool
  /-- This host sent an MP_FASTCLOSE (§3.5). -/
  fastCloseSent : Bool
  /-- §3.5: the sent fast close used Option R (RSTs on all subflows). -/
  fastCloseUsedRst : Bool
  /-- §3.5: Option A's remaining subflow has received its terminating RST. -/
  fastCloseRstReceived : Bool
  /-- §3.5: Option A's retransmission policy has given up after timeouts. -/
  fastCloseTimedOut : Bool
  /-- This host received an MP_FASTCLOSE carrying its own key (§3.5,
  `fastCloseValid`). -/
  fastCloseReceived : Bool
  /-- An implementation-specific connection-level send timeout expired (§3.3);
  this includes the timeout after which a connection whose subflows have all
  been closed with FIN exchanges, with no DATA_FIN received and acknowledged,
  "is treated as closed" (§3.3.3). -/
  sendTimeoutExpired : Bool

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
/- RFC 8684 §3.3.3, verbatim:

   A connection is considered closed once both hosts' DATA_FINs have
   been acknowledged by DATA_ACKs.

   As specified above, a standard TCP FIN on an individual subflow only
   shuts down the subflow on which it was sent.  If all subflows have
   been closed with a FIN exchange but no DATA_FIN has been received and
   acknowledged, the MPTCP connection is treated as closed only after a
   timeout.  This implies that an implementation will have TIME_WAIT
   states at both the subflow level and the connection level (see
   Appendix D).  This permits "break-before-make" scenarios where
   connectivity is lost on all subflows before a new one can be
   re-established.
-/
/- RFC 8684 §3.5, verbatim:

   *  Upon receipt of an ACK with MP_FASTCLOSE by Host B, containing the
      valid key, Host B answers on the same subflow with a TCP RST and
      tears down all subflows also through sending TCP RST signals.
      Host B can now close the whole MPTCP connection (it transitions
      directly to CLOSED state).
-/
/-- §3.3, §3.3.3, §3.5: when a connection is closed. `closed` is whether the
host treats the connection as closed.

* §3.3.3: "A connection is considered closed once both hosts' DATA_FINs have
  been acknowledged by DATA_ACKs": that makes it closed.
* §3.3: "A connection is not closed unless there has been a Data FIN exchange,
  an MP_FASTCLOSE (Section 3.5) message, or an implementation-specific
  connection-level send timeout." These are the only ways it becomes closed.
  §3.3.3 adds that with all subflows FIN-closed and no DATA_FIN received and
  acknowledged, it "is treated as closed only after a timeout".
* §3.5: an MP_FASTCLOSE closes it. Host B, on a valid MP_FASTCLOSE,
  "transitions directly to CLOSED state" (`FastCloseReceiveOk` requires it);
  Host A closes after Option R "immediately", or after Option A once the RST
  arrives or it gives up retransmitting. When Host A closes after Option A is
  its choice within these cases. Sending Option A alone does not permit
  leaving FASTCLOSE_WAIT before its response or timeout. -/
def ConnectionClosedOk (v : CloseView) (closed : Bool) : Prop :=
  (v.ownDataFinAcked = true ∧ v.peerDataFinAcked = true → closed = true) ∧
  (v.fastCloseReceived = true → closed = true) ∧
  (closed = true →
    (v.ownDataFinAcked = true ∧ v.peerDataFinAcked = true) ∨
    (v.fastCloseSent = true ∧
      (v.fastCloseUsedRst = true ∨ v.fastCloseRstReceived = true ∨ v.fastCloseTimedOut = true)) ∨
    v.fastCloseReceived = true ∨ v.sendTimeoutExpired = true)

/- RFC 8684 §3.4.2, verbatim:

   A subflow that is still functioning MUST be closed with a FIN
   exchange as in regular TCP, rather than using this option.  For more
   information, see Section 3.3.3.
-/
/-- The cases in which RFC 8684 and RFC 9293 let a host reset a subflow that is still
functioning. -/
inductive RstCause where
  /-- §3.3.3: once a DATA_FIN has been acknowledged, "any subflows where there
  is still outstanding data queued ... MAY be closed with a RST" (the RST
  itself is `CloseAfterDataFinOk`). -/
  | outstandingAfterDataFin
  /-- §3.3.2: "if some data needs to be retransmitted multiple times over a
  subflow, there is a risk of blocking the send window. In this case, the
  MPTCP sender can decide to terminate the subflow that is behaving badly by
  sending a RST". -/
  | blockingRetransmissions
  /-- §3.3.6: "If multiple retransmissions that indicate that a subflow is
  performing badly are triggered, this MAY lead to a host resetting the
  subflow with a RST." -/
  | underperforming
  /-- §3.6, reason 0x02: "the sending host does not have enough resources to
  support the terminated subflow". -/
  | lackOfResources
  /-- §3.5: the connection is being closed with MP_FASTCLOSE (Host A's RSTs,
  Host B's RSTs in reply; `FastCloseSendOk`, `FastCloseReceiveOk`). -/
  | fastClose
  /-- §3.3: a DSS checksum present though not negotiated, or absent though
  negotiated (`ReplyToChecksumPresence`). -/
  | checksumPresence
  /-- §3.7: a DSS checksum failed (`ChecksumFailureReply`). -/
  | checksumFailure
  /-- §3.7: an ACK for data without a Data ACK on an MP_JOIN subflow
  (`ReactToAckWithoutDataAck`). -/
  | ackWithoutDataAck
  /-- §3.3.1, §3.7: "If a mapping for that subflow-level sequence space does
  not arrive within a receive window of data, that subflow SHOULD be treated as
  broken, closed with a RST". -/
  | noMapping
  /-- RFC 9293 §3.10.5: the user's ABORT call on the subflow's TCP connection.
  In SYN-RECEIVED, ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 and CLOSE-WAIT, "Send a
  reset segment: <SEQ=SND.NXT><CTL=RST>". RFC 8684 §3.6: "A host sends a TCP
  RST in order to close a subflow or reject an attempt to open a subflow
  (MP_JOIN)." -/
  | userAbort
  /-- RFC 9293 §3.8.3 (MUST-20): "When the number of transmissions of the same
  segment reaches a threshold R2 greater than R1, close the connection." -/
  | retransmissionGiveUp
  deriving DecidableEq, Repr

/- RFC 9293 §3.10.5, verbatim:

   SYN-RECEIVED STATE

   ESTABLISHED STATE

   FIN-WAIT-1 STATE

   FIN-WAIT-2 STATE

   CLOSE-WAIT STATE

   *  Send a reset segment:

      <SEQ=SND.NXT><CTL=RST>

   *  All queued SENDs and RECEIVEs should be given "connection reset"
      notification; all segments queued for transmission (except for the
      RST formed above) or retransmission should be flushed.  Delete the
      TCB, enter CLOSED state, and return.
-/
/- RFC 9293 §3.8.3, verbatim:

   Excessive retransmission of the same segment by a TCP endpoint
   indicates some failure of the remote host or the internetwork path.
   This failure may be of short or long duration.  The following
   procedure MUST be used to handle excessive retransmissions of data
   segments (MUST-20):

   (c)  When the number of transmissions of the same segment reaches a
        threshold R2 greater than R1, close the connection.
-/

/- RFC 8684 §3.2, verbatim:

   If the token is accepted at Host B but the HMAC returned to Host A
   does not match the one expected, Host A MUST close the subflow with a
   TCP RST.  In this and all subsequent cases of sending a RST as
   described in this section, the sender SHOULD send an MP_TCPRST option
   (Section 3.6) on this RST packet with the reason code for an "MPTCP-
   specific error".
-/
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
/- RFC 8684 §3.3.6, verbatim:

   If multiple retransmissions that indicate that a subflow is
   performing badly are triggered, this MAY lead to a host resetting the
   subflow with a RST.  However, additional research is required to
   understand the heuristics of how and when to reset underperforming
   subflows.  For example, a highly asymmetric path may be misdiagnosed
   as underperforming.  A RST for this purpose SHOULD be accompanied by
   an "Unacceptable performance" MP_TCPRST option (Section 3.6).
-/
/- RFC 8684 §3.6, verbatim:

   *  Lack of resources (code 0x02).  This code indicates that the
      sending host does not have enough resources to support the
      terminated subflow.
-/
/- RFC 8684 §3.7, verbatim:

   *  If, however, an ACK is received for data (not just for the SYN)
      without a DSS option containing a Data ACK, the sender determines
      that the path is not MPTCP capable.  In the case of this occurring
      on an additional subflow (i.e., one started with MP_JOIN), the
      host MUST close the subflow with a RST, which SHOULD contain an
      MP_TCPRST option (Section 3.6) with a "Middlebox interference"
      reason code.
-/
/-- The MP_TCPRST reason code the RFC names for a cause, where it names one.
RFC 8684 §3.3.3: “an MP_TCPRST (Section 3.6) error code for "too much
outstanding data"”. RFC 8684 §3.3.6: “A RST for this purpose SHOULD be
accompanied by an "Unacceptable performance" MP_TCPRST option”. RFC 8684 §3.6:
"Lack of resources". RFC 8684 §3.3: “the reason code for an "MPTCP-
specific error"”. RFC 8684 §3.7: “a "Middlebox interference" reason code”, for
an ACK without a Data ACK and for a subflow with no mapping. §3.3.2, §3.5 and §3.7's checksum failure (a RST with
MP_FAIL) name none, and so do RFC 9293's ABORT call and R2 give-up. -/
def RstCause.reason? : RstCause → Option TcpRstReason
  | .outstandingAfterDataFin => some .tooMuchOutstandingData
  | .blockingRetransmissions => none
  | .underperforming => some .unacceptablePerformance
  | .lackOfResources => some .lackOfResources
  | .fastClose => none
  | .checksumPresence => some .mptcpSpecific
  | .checksumFailure => none
  | .ackWithoutDataAck => some .middleboxInterference
  | .noMapping => some .middleboxInterference
  | .userAbort => none
  | .retransmissionGiveUp => none

/- RFC 8684 §3.4.2, verbatim:

   A subflow that is still functioning MUST be closed with a FIN
   exchange as in regular TCP, rather than using this option.  For more
   information, see Section 3.3.3.
-/
/-- §3.4.2: "A subflow that is still functioning MUST be closed with a FIN
exchange as in regular TCP, rather than using this option. For more
information, see Section 3.3.3." A functioning subflow is closed with a FIN;
it is never closed through REMOVE_ADDR; a RST is allowed only in one of the
cases the RFC names (`RstCause`), and it carries the reason code the RFC
names for that case (`RstCause.reason?`, `RstReasonOk`). `causes` are the
cases that hold for the subflow when the host closes it. A subflow that no
longer functions (failed MP_JOIN handshake, declared failed after the
retransmission bound or an ICMP error, §3.3.6) is not restricted by this
rule. -/
def CloseFunctioningOk (functioning : Bool) (causes : List RstCause) (fallenBack : Bool) :
    SubflowClose → Prop
  | .fin => True
  | .rst opts => functioning = true →
      ∃ c ∈ causes, ∀ reason, c.reason? = some reason → RstReasonOk fallenBack reason opts
  | .removeAddr => functioning = false

/- RFC 8684 §3.4.2, verbatim:

   For security purposes, if a host receives a REMOVE_ADDR option, it
   must ensure that the affected path or paths are no longer in use
   before it instigates closure.  The receipt of REMOVE_ADDR SHOULD
   first trigger the sending of a TCP keepalive [RFC1122] on the path,
   and if a response is received, the path SHOULD NOT be removed.  If
   the path is found to still be alive, the receiving host SHOULD no
   longer use the specified address for future connections, but it is
   the responsibility of the host that sent the REMOVE_ADDR to shut down
   the subflow.  Before the address is removed, the requesting host MAY
   also use MP_PRIO (Section 3.3.8) to request that a path no longer be
   used.  Typical TCP validity tests on the subflow (e.g., ensuring that
   sequence and ACK numbers are correct) MUST also be undertaken.  An
   implementation can use indications of these test failures as part of
   intrusion detection or error logging.
-/
/-- §3.4.2: "if a host receives a REMOVE_ADDR option, it must ensure that the
affected path or paths are no longer in use before it instigates closure". -/
def RemoveAddrCloseOk (pathInUse closes : Bool) : Prop :=
  closes = true → pathInUse = false

/-! ## TCP validity checks (§3, §3.4.1, §3.4.2)

RFC 8684 §3: "standard TCP validity checks (such as ensuring that the sequence
number and acknowledgment number are within the window) MUST be undertaken
before processing any MPTCP signals, as described in [RFC5961]". RFC 8684
§3.4.1 repeats it for ADD_ADDR ("the receiver MUST undertake standard TCP validity checks, e.g., per
[RFC5961], before acting upon it"), §3.4.2 for REMOVE_ADDR. The checks are
RFC 9293 §3.10.7 with RFC 5961's stricter RST (§3.2), SYN (§4.2) and ACK (§5.2)
tests. -/

inductive TcpState where
  | listen
  | synSent
  | synReceived
  /-- ESTABLISHED and every later state. -/
  | synchronized
  deriving DecidableEq, Repr

structure TcpView where
  state : TcpState
  sndUna : UInt32
  sndNxt : UInt32
  rcvNxt : UInt32
  rcvWnd : Nat
  maxSndWnd : Nat

structure TcpSegment where
  flags : SegFlags
  seq : UInt32
  ackNum : UInt32
  /-- SEG.LEN: payload octets, plus one for SYN, plus one for FIN. -/
  segLen : Nat

/-- `x` lies in [lo, lo + w) modulo 2^32. -/
def inWin32 (lo : UInt32) (w : Nat) (x : Nat) : Bool := (x + 2 ^ 32 - lo.toNat) % 2 ^ 32 < w

/- RFC 9293 §3.10.7.4, verbatim:

         o  There are four cases for the acceptability test for an
            incoming segment:
-/
/-- RFC 9293 §3.10.7.4 (RFC 793 §3.3): the four acceptability cases. -/
def seqAcceptable (v : TcpView) (s : TcpSegment) : Bool :=
  if s.segLen = 0 then
    if v.rcvWnd = 0 then s.seq == v.rcvNxt else inWin32 v.rcvNxt v.rcvWnd s.seq.toNat
  else if v.rcvWnd = 0 then false
  else inWin32 v.rcvNxt v.rcvWnd s.seq.toNat ||
    inWin32 v.rcvNxt v.rcvWnd (s.seq.toNat + s.segLen - 1)

/- RFC 9293 §3.10.7.3, verbatim:

         o  If SND.UNA < SEG.ACK =< SND.NXT, then the ACK is acceptable.
            Some deployed TCP code has used the check SEG.ACK == SND.NXT
            (using "==" rather than "=<"), but this is not appropriate
            when the stack is capable of sending data on the SYN because
            the TCP peer may not accept and acknowledge all of the data
            on the SYN.
-/
/- RFC 9293 §3.10.7.4, verbatim:

         o  If the RCV.WND is zero, no segments will be acceptable, but
            special allowance should be made to accept valid ACKs, URGs,
            and RSTs.
-/
/- RFC 9293 §3.4, verbatim:

   Note that when the receive window is zero no segments should be
   acceptable except ACK segments.  Thus, it is possible for a TCP
   implementation to maintain a zero receive window while transmitting
   data and receiving ACKs.  A TCP receiver MUST process the RST and URG
   fields of all incoming segments, even when the receive window is zero
   (MUST-66).
-/
/-- RFC 9293 §3.10.7.4: at a zero receive window, "special allowance should be
made to accept valid ACKs, URGs, and RSTs". RFC 9293 §3.4: "A TCP receiver
MUST process the RST and URG fields of all incoming segments, even when the
receive window is zero (MUST-66)". A segment without SYN that starts at RCV.NXT carries those
fields even when its data does not fit the zero window: TCP processes its ACK
and URG and drops the data, as `TcpProtoSpec.ActionOk` reads it, so its MPTCP
options pass the TCP checks too (§3 of RFC 8684: the checks come before the
signals, they do not drop what TCP processes). A RST is checked on its own
(`tcpValid`). -/
def zeroWindowAllowed (v : TcpView) (s : TcpSegment) : Bool :=
  v.rcvWnd == 0 && s.seq == v.rcvNxt && !s.flags.syn

/-- RFC 9293: SND.UNA < SEG.ACK =< SND.NXT. -/
def ackNew (v : TcpView) (s : TcpSegment) : Bool :=
  let d := (s.ackNum.toNat + 2 ^ 32 - v.sndUna.toNat) % 2 ^ 32
  0 < d && d ≤ (v.sndNxt.toNat + 2 ^ 32 - v.sndUna.toNat) % 2 ^ 32

/- RFC 5961 §5.2, verbatim:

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
-/
/-- RFC 5961 §5.2: (SND.UNA − MAX.SND.WND) =< SEG.ACK =< SND.NXT. -/
def ackAcceptable (v : TcpView) (s : TcpSegment) : Bool :=
  let lo := (v.sndUna.toNat + 2 ^ 32 - v.maxSndWnd % 2 ^ 32) % 2 ^ 32
  (s.ackNum.toNat + 2 ^ 32 - lo) % 2 ^ 32 ≤ (v.sndNxt.toNat + 2 ^ 32 - lo) % 2 ^ 32

/- RFC 8684 §3, verbatim:

   Furthermore, standard TCP validity checks (such as ensuring that the
   sequence number and acknowledgment number are within the window) MUST
   be undertaken before processing any MPTCP signals, as described in
   [RFC5961], and initial subflow sequence numbers SHOULD be generated
   according to the recommendations in [RFC6528].
-/
/- RFC 5961 §3.2, verbatim:

   2) If the RST bit is set and the sequence number exactly matches the
      next expected sequence number (RCV.NXT), then TCP MUST reset the
      connection.
-/
/-- Whether a segment passes the TCP checks in the subflow's state.

* LISTEN: a SYN without ACK or RST (RFC 9293 §3.10.7.2).
* SYN-SENT: an ACK must acknowledge the SYN, a RST is acceptable only with
  such an ACK (RFC 9293 §3.10.7.3, RFC 5961 §3.2), and the segment carries SYN
  or RST.
* SYN-RECEIVED and synchronized: a RST must have SEG.SEQ = RCV.NXT exactly
  (RFC 5961 §3.2); a SYN is never acceptable (RFC 5961 §4.2, challenge ACK);
  otherwise the segment is acceptable (at a zero window, one that starts at
  RCV.NXT, `zeroWindowAllowed`), carries ACK, and the ACK is acceptable
  (SYN-RECEIVED: RFC 9293 §3.10.7.4; synchronized: RFC 5961 §5.2). -/
def tcpValid (v : TcpView) (s : TcpSegment) : Bool :=
  match v.state with
  | .listen => s.flags.syn && !s.flags.ack && !s.flags.rst
  | .synSent =>
    (!s.flags.ack || ackNew v s) && (!s.flags.rst || s.flags.ack) &&
      (s.flags.syn || s.flags.rst)
  | .synReceived =>
    if s.flags.rst then s.seq == v.rcvNxt
    else if s.flags.syn then false
    else (seqAcceptable v s || zeroWindowAllowed v s) && s.flags.ack && ackNew v s
  | .synchronized =>
    if s.flags.rst then s.seq == v.rcvNxt
    else if s.flags.syn then false
    else (seqAcceptable v s || zeroWindowAllowed v s) && s.flags.ack && ackAcceptable v s

/- RFC 8684 §3, verbatim:

   Furthermore, standard TCP validity checks (such as ensuring that the
   sequence number and acknowledgment number are within the window) MUST
   be undertaken before processing any MPTCP signals, as described in
   [RFC5961], and initial subflow sequence numbers SHOULD be generated
   according to the recommendations in [RFC6528].
-/
/- RFC 8684 §3.4.1, verbatim:

   The ADD_ADDR MPTCP option announces additional addresses (and,
   optionally, ports) on which a host can be reached (Figure 12).  This
   option can be used at any time during a connection, depending on when
   the sender wishes to enable multiple paths and/or when paths become
   available.  As with all MPTCP signals, the receiver MUST undertake
   standard TCP validity checks, e.g., per [RFC5961], before acting
   upon it.
-/
/- RFC 8684 §3.4.2, verbatim:

   For security purposes, if a host receives a REMOVE_ADDR option, it
   must ensure that the affected path or paths are no longer in use
   before it instigates closure.  The receipt of REMOVE_ADDR SHOULD
   first trigger the sending of a TCP keepalive [RFC1122] on the path,
   and if a response is received, the path SHOULD NOT be removed.  If
   the path is found to still be alive, the receiving host SHOULD no
   longer use the specified address for future connections, but it is
   the responsibility of the host that sent the REMOVE_ADDR to shut down
   the subflow.  Before the address is removed, the requesting host MAY
   also use MP_PRIO (Section 3.3.8) to request that a path no longer be
   used.  Typical TCP validity tests on the subflow (e.g., ensuring that
   sequence and ACK numbers are correct) MUST also be undertaken.  An
   implementation can use indications of these test failures as part of
   intrusion detection or error logging.
-/
/-- §3, §3.4.1, §3.4.2: a host acts on the MPTCP options of a segment only if
the segment passes the TCP checks. -/
def ProcessSignalsOk (v : TcpView) (s : TcpSegment) (processed : Bool) : Prop :=
  processed = true → tcpValid v s = true

/- RFC 8684 §2.7, verbatim:

   *  To address the threats identified in [RFC6181], the following
      steps are taken: keys are sent in the clear in the MP_CAPABLE
      messages; MP_JOIN messages are secured with HMAC-SHA256 ([RFC2104]
      using the algorithm in [RFC6234]) using those keys; and standard
      TCP validity checks are made on the other messages (ensuring that
      sequence numbers are in-window [RFC5961]).  Residual threats to
      MPTCP v0 were identified in [RFC7430], and those affecting the
      protocol (i.e., modifications to ADD_ADDR) have been incorporated
      in this document.  Further discussion of security can be found in
      Section 5.
-/
/- RFC 8684 §3, verbatim:

   Furthermore, standard TCP validity checks (such as ensuring that the
   sequence number and acknowledgment number are within the window) MUST
   be undertaken before processing any MPTCP signals, as described in
   [RFC5961], and initial subflow sequence numbers SHOULD be generated
   according to the recommendations in [RFC6528].
-/
/-- RFC 8684 §3: the "standard TCP validity checks" are TCP's own (RFC 9293 §3.10.7
with RFC 5961, and RFC 7323's PAWS and missing-TSopt checks where timestamps
are in use), as the TCP specification states them: the action TCP takes on
an arriving segment (`TcpProtoSpec.RxDecision.action`, allowed by
`TcpProtoSpec.ActionOk`). TCP has taken the segment when it processes it
(its ACK, URG, data and FIN), resets the connection by it, returns a passive
SYN-RECEIVED to LISTEN by it, or reopens TIME-WAIT with it. Every other
action drops the segment, with or without an ACK or RST in reply. -/
def TcpTook (d : TcpProtoSpec.RxDecision) : Bool :=
  match d.action with
  | .process | .reset | .toListen | .reopen => true
  | .dropSilent | .replyAck | .replyRst | .rstClose => false

/- RFC 8684 §2.7, verbatim:

   *  To address the threats identified in [RFC6181], the following
      steps are taken: keys are sent in the clear in the MP_CAPABLE
      messages; MP_JOIN messages are secured with HMAC-SHA256 ([RFC2104]
      using the algorithm in [RFC6234]) using those keys; and standard
      TCP validity checks are made on the other messages (ensuring that
      sequence numbers are in-window [RFC5961]).  Residual threats to
      MPTCP v0 were identified in [RFC7430], and those affecting the
      protocol (i.e., modifications to ADD_ADDR) have been incorporated
      in this document.  Further discussion of security can be found in
      Section 5.
-/
/- RFC 8684 §3, verbatim:

   Furthermore, standard TCP validity checks (such as ensuring that the
   sequence number and acknowledgment number are within the window) MUST
   be undertaken before processing any MPTCP signals, as described in
   [RFC5961], and initial subflow sequence numbers SHOULD be generated
   according to the recommendations in [RFC6528].
-/
/- RFC 8684 §3.4.1, verbatim:

   The ADD_ADDR MPTCP option announces additional addresses (and,
   optionally, ports) on which a host can be reached (Figure 12).  This
   option can be used at any time during a connection, depending on when
   the sender wishes to enable multiple paths and/or when paths become
   available.  As with all MPTCP signals, the receiver MUST undertake
   standard TCP validity checks, e.g., per [RFC5961], before acting
   upon it.
-/
/- RFC 8684 §3.4.2, verbatim:

   For security purposes, if a host receives a REMOVE_ADDR option, it
   must ensure that the affected path or paths are no longer in use
   before it instigates closure.  The receipt of REMOVE_ADDR SHOULD
   first trigger the sending of a TCP keepalive [RFC1122] on the path,
   and if a response is received, the path SHOULD NOT be removed.  If
   the path is found to still be alive, the receiving host SHOULD no
   longer use the specified address for future connections, but it is
   the responsibility of the host that sent the REMOVE_ADDR to shut down
   the subflow.  Before the address is removed, the requesting host MAY
   also use MP_PRIO (Section 3.3.8) to request that a path no longer be
   used.  Typical TCP validity tests on the subflow (e.g., ensuring that
   sequence and ACK numbers are correct) MUST also be undertaken.  An
   implementation can use indications of these test failures as part of
   intrusion detection or error logging.
-/
/-- §3, §3.4.1, §3.4.2: a host acts on the MPTCP options of a segment only if
TCP took the segment (`TcpTook`): "standard TCP validity checks ... MUST be
undertaken before processing any MPTCP signals". `d` is TCP's decision for
the segment. -/
def ProcessSignalsAfterTcpOk (d : TcpProtoSpec.RxDecision) (processed : Bool) : Prop :=
  processed = true → TcpTook d = true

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
/- RFC 8684 §3.4.1, verbatim:

   During normal MPTCP operation, it is unlikely that there will be
   sufficient TCP option space for ADD_ADDR to be included along with
   those for data sequence numbering (Section 3.3.1).  Therefore, it is
   expected that an MPTCP implementation will send the ADD_ADDR option
   on separate ACKs.  As discussed earlier, however, an MPTCP
   implementation MUST NOT treat duplicate ACKs with any MPTCP option,
   with the exception of the DSS option, as indications of congestion
   [RFC5681], and an MPTCP implementation SHOULD NOT send more than two
   duplicate ACKs in a row for signaling purposes.
-/
/- RFC 8684 Appendix A, verbatim:

   The ADD_ADDR option can be between 16 and 30 bytes, depending on
   (1) whether IPv4 or IPv6 is used and (2) whether or not the port
   number is present.  It is unlikely that such signaling would fit in a
   data packet (although if there is space, it is fine to include it).
   It is recommended that duplicate ACKs not be used with any other
   payload or options, in order to transmit these rare signals.  Note
   that this is the reason for mandating that duplicate ACKs with MPTCP
   options not be taken as a signal of congestion.
-/
/-- RFC 8684 §3: "an MPTCP implementation receiving a duplicate ACK that contains
an MPTCP option MUST NOT treat it as a signal of congestion". RFC 8684 §3.4.1:
"an MPTCP implementation MUST NOT treat duplicate ACKs with any MPTCP option,
with the exception of the DSS option, as indications of congestion". `isDupAck` is
RFC 5681 §2's duplicate ACK.

The §3.4.1 sentence opens with "As discussed earlier", so it restates the §3
rule and its DSS exception says what that rule means. The §3 rule exists
because "an implementation may choose to send duplicate ACKs containing the
additional signaling information" (Appendix A: "this is the reason for
mandating that duplicate ACKs with MPTCP options not be taken as a signal of
congestion"); the DSS, with its Data ACK, is on nearly every segment of an
MPTCP subflow, including the duplicate ACKs a receiver sends for a lost
segment. So a duplicate ACK whose only MPTCP options are DSS may count toward
congestion (RFC 5681 fast retransmit); one carrying any other MPTCP option MUST
NOT. Not counting is always allowed. -/
def DupAckCongestionOk (isDupAck : Bool) (opts : List MptcpOption)
    (countedAsCongestion : Bool) : Prop :=
  countedAsCongestion = true → isDupAck = true →
    ∀ o ∈ opts, ∃ d, o = MptcpOption.dss d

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
/- RFC 8684 §3.4.1, verbatim:

   During normal MPTCP operation, it is unlikely that there will be
   sufficient TCP option space for ADD_ADDR to be included along with
   those for data sequence numbering (Section 3.3.1).  Therefore, it is
   expected that an MPTCP implementation will send the ADD_ADDR option
   on separate ACKs.  As discussed earlier, however, an MPTCP
   implementation MUST NOT treat duplicate ACKs with any MPTCP option,
   with the exception of the DSS option, as indications of congestion
   [RFC5681], and an MPTCP implementation SHOULD NOT send more than two
   duplicate ACKs in a row for signaling purposes.
-/
/-- RFC 8684 §3: "an MPTCP implementation SHOULD NOT send more than two duplicate
ACKs in a row for the purposes of sending MPTCP options alone, in order to
ensure that no middleboxes misinterpret this as a sign of congestion". RFC 8684
§3.4.1 repeats it "for signaling purposes". `run` is the segments a host sends on a
subflow, in order; an entry is true when the segment is a duplicate ACK
(RFC 5681 §2) sent only to carry MPTCP signaling options. No three in a row
are. The handshake ACKs of §3.1 and §3.2 and the retransmitted MP_FASTCLOSE
of §3.5 are sent under their own rules and are not such segments. -/
def SignalDupAcksOk (run : List Bool) : Prop :=
  ∀ i, run[i]? = some true → run[i + 1]? = some true → run[i + 2]? ≠ some true

/-! ## ADD_ADDR, REMOVE_ADDR and Address IDs (§3.2, §3.4) -/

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
/-- §3.4.1: a fresh ADD_ADDR (E = 0) carries the correct truncated HMAC. -/
def addAddrSenderOk (senderKey receiverKey : UInt64) (a : AddAddr) : Prop :=
  a.echo = false → a.truncHmac = some (addAddrHmac senderKey receiverKey a.addrId a.addr a.port)

/- RFC 8684 §3.4.1, verbatim:

   The "E" flag exists to provide reliability for this option.  Because
   this option will often be sent on pure ACKs, there is no guarantee of
   reliability.  Therefore, a receiver receiving a fresh ADD_ADDR option
   (where E=0) will send the same option back to the sender, but not
   including the HMAC and with E=1, to indicate receipt.  According to
   local policy, the lack of this type of "echo" can indicate to the
   initial ADD_ADDR sender that the ADD_ADDR needs to be retransmitted.
-/
/-- §3.4.1: a receiver of a fresh ADD_ADDR echoes the same option back with
E = 1 and no HMAC. -/
def addAddrEcho (a : AddAddr) : AddAddr := { a with echo := true, truncHmac := none }

/- RFC 8684 §3.4.1, verbatim:

   All Address IDs learned via either MP_JOIN or ADD_ADDR SHOULD be
   stored by the receiver in a data structure that gathers all the
   Address-ID-to-address mappings for a connection (identified by a
   token pair).  In this way, there is a stored mapping between the
   Address ID, observed source address, and token pair for future
   processing of control information for a connection.  Note that an
   implementation MAY discard incoming address advertisements at will --
   for example, to avoid updating mapping state or because advertised
   addresses are of no use to it (for example, IPv6 addresses when it
   has IPv4 only).  Therefore, a host MUST treat address advertisements
   as soft state, and it MAY choose to refresh advertisements
   periodically.  Note also that an implementation MAY choose to cache
   these address advertisements even if they are not currently relevant
   but may be relevant in the future, such as IPv4 addresses when IPv6
   connectivity is available but IPv4 is awaiting DHCP.
-/
/-- §3.4.1: what a receiver does with an ADD_ADDR. -/
inductive AddAddrAction where
  | ignore
  | acceptAndEcho (echo : AddAddr)
  deriving Repr

/- RFC 8684 §3.4.1, verbatim:

   All Address IDs learned via either MP_JOIN or ADD_ADDR SHOULD be
   stored by the receiver in a data structure that gathers all the
   Address-ID-to-address mappings for a connection (identified by a
   token pair).  In this way, there is a stored mapping between the
   Address ID, observed source address, and token pair for future
   processing of control information for a connection.  Note that an
   implementation MAY discard incoming address advertisements at will --
   for example, to avoid updating mapping state or because advertised
   addresses are of no use to it (for example, IPv6 addresses when it
   has IPv4 only).  Therefore, a host MUST treat address advertisements
   as soft state, and it MAY choose to refresh advertisements
   periodically.  Note also that an implementation MAY choose to cache
   these address advertisements even if they are not currently relevant
   but may be relevant in the future, such as IPv4 addresses when IPv6
   connectivity is available but IPv4 is awaiting DHCP.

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

   The "E" flag exists to provide reliability for this option.  Because
   this option will often be sent on pure ACKs, there is no guarantee of
   reliability.  Therefore, a receiver receiving a fresh ADD_ADDR option
   (where E=0) will send the same option back to the sender, but not
   including the HMAC and with E=1, to indicate receipt.  According to
   local policy, the lack of this type of "echo" can indicate to the
   initial ADD_ADDR sender that the ADD_ADDR needs to be retransmitted.
-/
/-- §3.4.1: "an implementation MAY discard incoming address advertisements at
will", so ignoring is always allowed. A host that accepts a fresh ADD_ADDR
"will send the same option back to the sender, but not including the HMAC and
with E=1". "If a host receives an ADD_ADDR option for which it cannot validate
the HMAC, it SHOULD silently ignore the option": "The rationale for the HMAC
is to prevent unauthorized entities from injecting ADD_ADDR signals in an
attempt to hijack a connection", and the RFC names no case for accepting an
unauthenticated one. So a host accepts and echoes only an ADD_ADDR whose HMAC
is the one its sender computes (`addAddrSenderOk`): the peer's key first,
then this host's. The TCP checks come first (`ProcessSignalsOk`). -/
def AddAddrReceive (peerKey ownKey : UInt64) (a : AddAddr) (act : AddAddrAction) : Prop :=
  match act with
  | .ignore => True
  | .acceptAndEcho e =>
    a.echo = false ∧
      a.truncHmac = some (addAddrHmac peerKey ownKey a.addrId a.addr a.port) ∧
      e = addAddrEcho a

/- RFC 8684 §3.4.1, verbatim:

   Every address has an Address ID that can be used for uniquely
   identifying the address within a connection for address removal.  The
   Address ID is also used to identify MP_JOIN options (see Section 3.2)
   relating to the same address, even when address translators are in
   use.  The Address ID MUST uniquely identify the address for the
   sender of the option (within the scope of the connection); the
   mechanism for allocating such IDs is implementation specific.
-/
/-- A host's own Address IDs and the addresses they stand for. -/
abbrev AddrTable := List (UInt8 × IpAddr)

/- RFC 8684 §3.2, verbatim:

   The Address IDs of the subflow used in the initial SYN exchange of
   the first subflow in the connection are implicit and have the value
   zero.  A host MUST store the mappings between Address IDs and
   addresses both for itself and the remote host.  An implementation
   will also need to know which local and remote Address IDs are
   associated with which established subflows, for when addresses are
   removed from a local or remote host.
-/
/-- §3.2: "The Address IDs of the subflow used in the initial SYN exchange of
the first subflow in the connection are implicit and have the value zero."
A host's table starts with ID 0 for its address on the first subflow. -/
def initialAddrTable (firstSubflowAddr : IpAddr) : AddrTable := [(0, firstSubflowAddr)]

/- RFC 8684 §3.2, verbatim:

   The MP_JOIN option includes an "Address ID".  This is an identifier
   generated by the sender of the option, used to identify the source
   address of this packet, even if the IP header has been changed in
   transit by a middlebox.  The numeric value of this field is generated
   by the sender and must map uniquely to a source IP address for the
   sending host.  The Address ID allows address removal (Section 3.4.2)
   without needing to know what the source address at the receiver is,
   thus allowing address removal through NATs.  The Address ID also
   allows correlation between new subflow setup attempts and address
   signaling (Section 3.4.1), to prevent setting up duplicate subflows
   on the same path, if an MP_JOIN and ADD_ADDR are sent at the same
   time.
-/
/- RFC 8684 §3.4.1, verbatim:

   Every address has an Address ID that can be used for uniquely
   identifying the address within a connection for address removal.  The
   Address ID is also used to identify MP_JOIN options (see Section 3.2)
   relating to the same address, even when address translators are in
   use.  The Address ID MUST uniquely identify the address for the
   sender of the option (within the scope of the connection); the
   mechanism for allocating such IDs is implementation specific.
-/
/-- §3.2: an MP_JOIN Address ID "must map uniquely to a source IP address for
the sending host"; §3.4.1: "The Address ID MUST uniquely identify the address
for the sender of the option (within the scope of the connection)", one ID
space for MP_JOIN and ADD_ADDR. An ID already in the table MUST stand for the
same address. -/
def addrIdOk (t : AddrTable) (addrId : UInt8) (addr : IpAddr) : Prop :=
  ∀ a, (addrId, a) ∈ t → a = addr

end MptcpSpec

end
