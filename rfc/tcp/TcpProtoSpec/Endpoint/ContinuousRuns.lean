import TcpProtoSpec.Endpoint.ApplicationCalls
import TcpProtoSpec.Endpoint.WindowProbes

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.9.1.2, verbatim:

  A TCP endpoint MAY implement PUSH flags on SEND calls (MAY-15).  If
  PUSH flags are not implemented, then the sending TCP peer: (1) MUST
  NOT buffer data indefinitely (MUST-60), and (2) MUST set the PSH bit
  in the last buffered segment (i.e., when there is no more queued data
  to be sent) (MUST-61).  The remaining description below assumes the
  PUSH flag is supported on SEND calls.
-/

/-- Sending is held off for a reason the RFCs allow to last indefinitely:
the peer's window is zero (RFC 9293 §3.8.6.1: "A TCP implementation MAY keep
its offered receive window closed indefinitely (MAY-8)"), or the effective
send MSS leaves no room for data (§3.7.1, MUST-16). -/
def sendHeld (net : Network) (a : Agreed) (p : List Event) : Prop :=
  (∃ b, peerAckWindow a p = some (b, 0)) ∨
  ∀ mmsS hdr opt, effSndMss (sendMssNow net.version a p) mmsS hdr opt = 0

/-- MUST-60 over an endless run `r` of the endpoint (`r n` its n-th entry),
for an interface without PUSH flags: whenever data is queued, later new
data is sent, or the connection ends, or from some point on sending stays
held off as `sendHeld` allows. A run whose clock stops is not a run of the
endpoint, so the premise asks that time grows without bound. -/
def NoIndefiniteBuffering (cfg : EndpointConfig) (net : Network) (a : Agreed) (r : Nat → Entry Message) : Prop :=
  let pre (n : Nat) : List (Entry Message) := (List.range n).map r
  cfg.pushFlags = false → (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n, 0 < queued a (pre n) →
    (∃ k x m, n ≤ k ∧ r k = .sent x m ∧ 0 < newOctets a (proj (pre k)) x.seg) ∨
    (∃ k, n ≤ k ∧ ended (proj (pre k)) = true) ∨
    (∃ k, n ≤ k ∧ ∀ j, k ≤ j → sendHeld net a (proj (pre j)))

/- RFC 9293 §3.8.6, verbatim:

  If the window shrinks to zero, the TCP
  implementation MUST probe it in the standard way (described below)
  (MUST-35).
-/

/- RFC 9293 §3.8.6.1, verbatim:

  The sending TCP peer must regularly transmit at least one octet of
  new data (if available), or retransmit to the receiving TCP peer even
  if the send window is zero, in order to "probe" the window.  This
  retransmission is essential to guarantee that when either TCP peer
  has a zero window the reopening of the window will be reliably
  reported to the other.  This is referred to as Zero-Window Probing
  (ZWP) in other documents.

  Probing of zero (offered) windows MUST be supported (MUST-36).
-/

/-- MUST-35 and MUST-36 over an endless run `r` of the endpoint: whenever the
peer's window is zero and there is data to send (queued by SEND, or sent and
not yet acknowledged), this side later sends a segment carrying an octet of
the stream (new data or a retransmission; not a keep-alive or an <RST>),
unless the connection ends or the window opens first. Applied at every
point, the probes recur for as long as the window stays closed: "must
regularly transmit at least one octet of new data (if available), or
retransmit ... even if the send window is zero". A run whose clock stops is
not a run of the endpoint, so the premise asks that time grows without
bound. -/
def ZeroWindowProbed (a : Agreed) (r : Nat → Entry Message) : Prop :=
  let pre (n : Nat) : List (Entry Message) := (List.range n).map r
  (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n, (∃ b, peerAckWindow a (proj (pre n)) = some (b, 0)) →
    (0 < queued a (pre n) ∨ sentOctets a (proj (pre n)) ≠ [] ∨
      ((pre n).any Entry.closeCall = true ∧ (ourFinSeq (proj (pre n))).isNone = true)) →
    (∃ k x m, n ≤ k ∧ r k = .sent x m ∧
      ((streamSend a (proj (pre k)) x.seg = true ∧ x.seg.data ≠ []) ∨
        isWindowProbe a (pre k) x.seg = true)) ∨
    (∃ k, n ≤ k ∧ ended (proj (pre k)) = true) ∨
    (∃ k b w, n ≤ k ∧ peerAckWindow a (proj (pre k)) = some (b, w) ∧ 0 < w)

/- RFC 6298 §5, verbatim:

   (5.1) Every time a packet containing data is sent (including a
         retransmission), if the timer is not running, start it running
         so that it will expire after RTO seconds (for the current value
         of RTO).

   (5.2) When all outstanding data has been acknowledged, turn off the
         retransmission timer.

   (5.3) When an ACK is received that acknowledges new data, restart the
         retransmission timer so that it will expire after RTO seconds
         (for the current value of RTO).

   When the retransmission timer expires, do the following:

   (5.4) Retransmit the earliest segment that has not been acknowledged
         by the TCP receiver.
-/

/- RFC 9293 §3.10.8, verbatim:

     RETRANSMISSION TIMEOUT

     *  For any state if the retransmission timeout expires on a segment
        in the retransmission queue, send the segment at the front of the
        retransmission queue again, reinitialize the retransmission timer,
        and return.
-/

/-- RFC 9293 §3.10.8 and RFC 6298 §5 over an endless run `r` of the endpoint
(`r n` its n-th entry): the retransmission timer runs while anything is
outstanding (5.1, 5.2; 5.3 restarts it), it expires after RTO seconds, and
on expiry "Retransmit the earliest segment that has not been acknowledged"
(5.4). So whenever SND.UNA is outstanding, a later segment of the stream
carries it again, unless it is acknowledged first or the connection ends (a
timeout close, §3.8.3, or any other). `RetransmittedOnExpiry` states the
same of a complete log, where the expiries are entries of the log; on an
endless run the timer's expiry is itself the obligation. A run whose clock
stops is not a run of the endpoint, so the premise asks that time grows
without bound. -/
def RetransmittedInRun (a : Agreed) (r : Nat → Entry Message) : Prop :=
  let pre (n : Nat) : List (Entry Message) := (List.range n).map r
  (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n y, earliestOutstanding a (proj (pre n)) = some y →
    (∃ k x m, n ≤ k ∧ r k = .sent x m ∧ streamSend a (proj (pre k)) x.seg = true ∧
      occupies x.seg y = true) ∨
    (∃ k, n ≤ k ∧ outstanding (sndState a (proj (pre k))) y = false) ∨
    (∃ k, n ≤ k ∧ ended (proj (pre k)) = true)

/- RFC 9293 §3.10.1, verbatim:

   CLOSED STATE (i.e., TCB does not exist)

   [...]  If active and the remote socket is unspecified, return
      "error: remote socket unspecified"; if active and the remote
      socket is specified, issue a SYN segment.  An initial send
      sequence number (ISS) is selected.  A SYN segment of the form
      <SEQ=ISS><CTL=SYN> is sent.
-/

/- RFC 9293 §3.10.4, verbatim:

   LISTEN STATE

   *  Any outstanding RECEIVEs are returned with "error: closing"
      responses.  Delete TCB, enter CLOSED state, and return.

   SYN-SENT STATE

   *  Delete the TCB and return "error: closing" responses to any queued
      SENDs, or RECEIVEs.

   SYN-RECEIVED STATE

   *  If no SENDs have been issued and there is no pending data to send,
      then form a FIN segment and send it, and enter FIN-WAIT-1 state;
      otherwise, queue for processing after entering ESTABLISHED state.

   ESTABLISHED STATE

   *  Queue this until all preceding SENDs have been segmentized, then
      form a FIN segment and send it.  In any case, enter FIN-WAIT-1
      state.

   FIN-WAIT-1 STATE

   FIN-WAIT-2 STATE

   *  Strictly speaking, this is an error and should receive an "error:
      connection closing" response.  An "ok" response would be
      acceptable, too, as long as a second FIN is not emitted (the first
      FIN may be retransmitted, though).

   CLOSE-WAIT STATE

   *  Queue this request until all preceding SENDs have been
      segmentized; then send a FIN segment, enter LAST-ACK state.
-/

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

     CLOSING STATE

     LAST-ACK STATE

     TIME-WAIT STATE

     *  Respond with "ok" and delete the TCB, enter CLOSED state, and
        return.
-/

/-- RFC 9293 §§3.10.1, 3.10.4, 3.10.5 over an endless run `r` of the endpoint
(`r n` its n-th entry): the application's calls are carried out, as
`EndpointFinished` says of a complete log.

* ABORT: in every state the TCB is deleted (§3.10.5), so after an ABORT the
  connection ends.
* CLOSE: in LISTEN and SYN-SENT the TCB is deleted; in ESTABLISHED and
  CLOSE-WAIT the FIN goes out once "all preceding SENDs have been
  segmentized"; in SYN-RECEIVED likewise, at once when no SEND was issued,
  else after entering ESTABLISHED (§3.10.4). So after a CLOSE this side's
  FIN goes out or the connection ends, unless from some point on the data
  before the FIN stays queued with sending held off as `sendHeld` allows
  (MUST-60 lets that last), or the connection stays in SYN-RECEIVED with a
  SEND issued.
* An active OPEN for a valid remote address, made while the connection had
  sent and processed nothing: "issue a SYN segment" (§3.10.1), so an
  initial <SYN> goes out or the connection ends.

A run whose clock stops is not a run of the endpoint, so the premise asks
that time grows without bound. -/
def CallsCarriedOutInRun (net : Network) (a : Agreed) (r : Nat → Entry Message) : Prop :=
  let pre (n : Nat) : List (Entry Message) := (List.range n).map r
  (∀ t, ∃ n, t ≤ (r n).time) →
  ∀ n,
    ((pre n).any Entry.abortCall = true → ∃ k, n ≤ k ∧ ended (proj (pre k)) = true) ∧
    ((pre n).any Entry.closeCall = true →
      (∃ k, n ≤ k ∧ ((ourFinSeq (proj (pre k))).isSome || ended (proj (pre k))) = true) ∨
      (∃ k, n ≤ k ∧ ∀ j, k ≤ j →
        (0 < queued a (pre j) ∧ sendHeld net a (proj (pre j))) ∨
        (phase a (proj (pre j)) = .synReceived ∧ 0 < written (pre j)))) ∧
    (∀ t l rt, r n = .user t (.openActive l false rt) → net.remoteInvalid = false →
      phase a (proj (pre n)) = .start →
      (∃ k x m, n < k ∧ r k = .sent x m ∧ x.seg.isInitialSyn = true) ∨
      (∃ k, n ≤ k ∧ ended (proj (pre k)) = true))

end TcpProtoSpec
