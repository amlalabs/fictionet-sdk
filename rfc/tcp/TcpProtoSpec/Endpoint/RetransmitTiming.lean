import TcpProtoSpec.Endpoint.LossDetection

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 6298 §5, verbatim:

  5.  Managing the RTO Timer

     An implementation MUST manage the retransmission timer(s) in such a
     way that a segment is never retransmitted too early, i.e., less than
     one RTO after the previous transmission of that segment.

     The following is the RECOMMENDED algorithm for managing the
     retransmission timer:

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

     (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
           maximum value discussed in (2.5) above may be used to provide
           an upper bound to this doubling operation.

     (5.6) Start the retransmission timer, such that it expires after RTO
           seconds (for the value of RTO after the doubling operation
           outlined in 5.5).

     (5.7) If the timer expires awaiting the ACK of a SYN segment and the
           TCP implementation is using an RTO less than 3 seconds, the RTO
           MUST be re-initialized to 3 seconds when data transmission
           begins (i.e., after the three-way handshake completes).

           This represents a change from the previous version of this
           document [PA00] and is discussed in Appendix A.

     Note that after retransmitting, once a new RTT measurement is
     obtained (which can only happen when new data has been sent and
     acknowledged), the computations outlined in Section 2 are performed,
     including the computation of RTO, which may result in "collapsing"
     RTO back down after it has been subject to exponential back off (rule
     5.5).

     Note that a TCP implementation MAY clear SRTT and RTTVAR after
     backing off the timer multiple times as it is likely that the current
     SRTT and RTTVAR are bogus in this situation.  Once SRTT and RTTVAR
     are cleared, they should be initialized with the next RTT sample
     taken per (2.2) rather than using (2.3).
-/

/- RFC 9293 §3.8.1, verbatim:

  The RTO MUST be computed according to the algorithm in [10],
  including Karn's algorithm for taking RTT samples (MUST-18).
-/

/- RFC 6675 §4, verbatim:

   NextSeg ():

      This routine uses the scoreboard data structure maintained by the
      Update() function to determine what to transmit based on the SACK
      information that has arrived from the data receiver (and hence
      been marked in the scoreboard).  NextSeg () MUST return the
      sequence number range of the next segment that is to be
      transmitted, per the following rules:

      (1) If there exists a smallest unSACKed sequence number 'S2' that
          meets the following three criteria for determining loss, the
          sequence range of one segment of up to SMSS octets starting
          with S2 MUST be returned.
-/

/- RFC 1191 §6.4, verbatim:

   Alternatively, the retransmission could be done in immediate response
   to a notification that the Path MTU has changed, but only for the
   specific connection specified by the Datagram Too Big message.  The
   datagram size used in the retransmission should, of course, be no
   larger than the new PMTU.

          Note: One MUST not retransmit in response to every Datagram
          Too Big message, since a burst of several oversized segments
          will give rise to several such messages and hence several
          retransmissions of the same data.  If the new estimated PMTU
          is still wrong, the process repeats, and there is an
          exponential growth in the number of superfluous segments sent!

          This means that the TCP layer must be able to recognize when a
          Datagram Too Big notification actually decreases the PMTU that
          it has already used to send a datagram on the given
          connection, and should ignore any other notifications.
-/

/-- The last transmission of position `y` in the stream, if any. -/
def lastTxOf (a : Agreed) (tr : List (Entry Message)) (y : UInt32) : Option Tx :=
  (prefixes tr).foldl (fun acc pe => match pe.2 with
    | .sent x _ => if streamSend a (proj pe.1) x.seg && occupies x.seg y then some x else acc
    | _ => acc) none

/-- A path-MTU retry can use a position that was outstanding at the
reduction and whose last transmission before that cut exceeded the new limit. -/
structure PathMtuRetryCut (a : Agreed) (beforeCut : List (Entry Message))
    (y : UInt32) (limit : Nat) : Prop where
  outstandingAtCut : outstanding (sndState a (proj beforeCut)) y = true
  oversizedBeforeCut : ∃ s, lastTxOf a beforeCut y = some s ∧ limit < s.bytes.length + s.loc.ipOptionSize

/-- RFC 6298 §5: "An implementation MUST manage the retransmission timer(s)
in such a way that a segment is never retransmitted too early, i.e., less
than one RTO after the previous transmission of that segment."

Every retransmitted position of a sent segment was last transmitted at
least one RTO before, the RTO in force at that transmission (the timer of
§5.1 "will expire after RTO seconds (for the current value of RTO)"). A fast
retransmit (RFC 5681 §3.2) is "without waiting for the retransmission timer
to expire", and so is the first retransmission of each position `y` during an
evidence-backed loss recovery episode of §4.3 (`(lossEpisode a pe.1).1.isSome
∧ episodeRetransmitted a pe.1 y = false`) when loss evidence exists for it:
either RFC 6675 §4 `sackIsLost a pe.1 y = true`, or the segment starts at
`SND.UNA` after 3 duplicate ACKs, or
on the evidence that opened the current episode: RFC 6675 §5 step (4.3),
"Retransmit the first data segment presumed dropped -- the segment starting
with sequence number HighACK + 1", is decided when recovery is entered, so
the `.lossDetected` entry that opened the episode (open ever since) found
`sackIsLost` of `SND.UNA`, and `SND.UNA` has not moved since.

RFC 6582 §3.2 step 3: "If this ACK does *not* acknowledge all of the data up
to and including recover, then this is a partial ACK. In this case,
retransmit the first unacknowledged segment." Every partial ACK asks for
that retransmission, whatever was retransmitted before it. So a segment
that starts at `SND.UNA`, while the episode is open and an ACK received in
it moved `SND.UNA` to where it is, may be retransmitted at once when no
position it retransmits was retransmitted since that ACK (the fast
retransmit can have carried our FIN, and a partial ACK that stops at the
FIN then asks for the FIN again).
Any other retransmission of the same position `y` in the same episode,
or any retransmission without loss evidence outside fast recovery (other than
a zero-window probe), requires at least one RTO and an intervening
`timerExpired`, so the backoff of §5.5 applies to it.

RFC 1191 §6.4: "the retransmission could be done in immediate response to a
notification that the Path MTU has changed, but only for the specific
connection specified by the Datagram Too Big message", and "One MUST not
retransmit in response to every Datagram Too Big message ... the TCP layer
must be able to recognize when a Datagram Too Big notification actually
decreases the PMTU that it has already used to send a datagram on the given
connection". So a position may also be retransmitted at once in the
response to a path-MTU reduction of this connection (`.pathMtuReduced`, IP's
validated Packet Too Big) that is below the size of the position's last
transmission. That transmission then fits the new limit (`SendOk`: "no
larger than the new PMTU"), so a later notice of the same or a larger size
allows no second immediate retransmission of it.

RFC 9293 §3.5, simultaneous initiation (Figure 7): "2. SYN-SENT -->
<SEQ=100><CTL=SYN> ... 3. SYN-RECEIVED <-- <SEQ=300><CTL=SYN> <-- SYN-SENT ... 5.
SYN-RECEIVED --> <SEQ=100><ACK=301><CTL=SYN,ACK> ...". RFC 9293 §3.10.7.3 (SYN-SENT
STATE, fourth, the SYN bit): "Otherwise, enter SYN-RECEIVED, form a SYN,ACK
segment <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK> ... and send it." That <SYN,ACK> goes at
ISS while our SYN at ISS is still outstanding, so it retransmits ISS at once, with
no loss evidence and no timer. So the first <SYN,ACK> this side sends may also
retransmit its ISS at once.

A passive open in SYN-RECEIVED that gets the peer's SYN again at IRS answers it with
its <SYN,ACK> again (`passiveSynRetry`, which makes the log owe `.synAck`): the
peer's SYN shows that our <SYN,ACK> did not arrive. So a <SYN,ACK> the log owes may
also resend ISS at once. Any other later <SYN,ACK> resending ISS needs the timer.

RFC 5681 §3.1: after a retransmission timeout the sender is in slow start
from one segment and sends again what it had sent from SND.UNA on ("go-back-N",
RFC 6582 §4: "after a retransmit timeout, the TCP data sender retransmits
three consecutive packets that have already been received by the data
receiver"). So a position that was outstanding
when a retransmission timer expired with data outstanding, and has not been
sent since, may be sent again once, whenever the window lets it, even before
its own last transmission plus RTO. -/
def RetransmitTimingOk (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ =>
      let q := proj pe.1
      fastRetransmit a pe.1 x = false →
      ∀ y, retransmits a q x.seg y = true →
        ((lossEpisode a pe.1).1.isSome = true ∧
          ((episodeRetransmitted a pe.1 y = false ∧
            (sackIsLost a pe.1 y = true ∨
             (x.seg.firstDataSeq = (sndState a q).una ∧
               (3 ≤ dupAcks a pe.1 ∨ 3 ≤ sackDupAcks a pe.1 ∨
                ∃ k t z, k < pe.1.length ∧ pe.1[k]? = some (.lossDetected t z) ∧
                  (lossEpisode a (pe.1.take k)).1.isNone = true ∧
                  (∀ j, k < j → j ≤ pe.1.length → (lossEpisode a (pe.1.take j)).1.isSome = true) ∧
                  sackIsLost a (pe.1.take k) (sndState a q).una = true ∧
                  (sndState a (proj (pe.1.take k))).una = (sndState a q).una)))) ∨
           (x.seg.firstDataSeq = (sndState a q).una ∧
             ∃ j r m', j < pe.1.length ∧ pe.1[j]? = some (.received r m') ∧
               (lossEpisode a (pe.1.take j)).1.isSome = true ∧
               acksNew a (proj (pe.1.take j)) r = true ∧
               (sndState a (proj (pe.1.take (j + 1)))).una = (sndState a q).una ∧
               ∀ i s n, j < i → i < pe.1.length → pe.1[i]? = some (.sent s n) →
                 retransmits a (proj (pe.1.take i)) s.seg y = false))) ∨
        (∃ t0 r0, lastSend p a pe.1 y = some (t0, r0) ∧ (t0 : Rat) + r0 ≤ x.t ∧
          (isProbe a q x.seg = false →
            ∃ k e, k < pe.1.length ∧ pe.1[k]? = some e ∧ t0 ≤ e.time ∧
              (match e with | .timerExpired _ => True | _ => False) ∧
              ∀ j, k < j → j < pe.1.length → ∀ s m, pe.1[j]? = some (.sent s m) →
                occupies s.seg y = false ∨ streamSend a (proj (pe.1.take j)) s.seg = false)) ∨
        (∃ j t n, pe.1[j]? = some (.wire (.pathMtuReduced t n)) ∧ inResponse pe.1 j pe.1.length = true ∧
          ∃ s, lastTxOf a pe.1 y = some s ∧ n < s.bytes.length + s.loc.ipOptionSize) ∨
        (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ (ourSyns q).any (·.isSynAck) = false) ∨
        (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ Reply.synAck ∈ owedReplies a q) ∨
        (∃ k t, k < pe.1.length ∧ pe.1[k]? = some (.timerExpired t) ∧
          earliestOutstanding a (proj (pe.1.take k)) ≠ none ∧
          outstanding (sndState a (proj (pe.1.take k))) y = true ∧
          ∀ j, k < j → j < pe.1.length → ∀ s m', pe.1[j]? = some (.sent s m') →
            occupies s.seg y = false ∨ streamSend a (proj (pe.1.take j)) s.seg = false)
    | _ => True

/-- Timing of a retransmission at the next send. -/
def RetransmitTimingAtSend {M : Type} (rto : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (delayedPathMtuRetry : Bool := false) : Prop :=
  let q := proj tr
  fastRetransmit a tr x = false →
  ∀ y, retransmits a q x.seg y = true →
    ((lossEpisode a tr).1.isSome = true ∧
      ((episodeRetransmitted a tr y = false ∧
        (sackIsLost a tr y = true ∨
         (x.seg.firstDataSeq = (sndState a q).una ∧
           (3 ≤ dupAcks a tr ∨ 3 ≤ sackDupAcks a tr ∨
            ∃ k t z, k < tr.length ∧ tr[k]? = some (.lossDetected t z) ∧
              (lossEpisode a (tr.take k)).1.isNone = true ∧
              (∀ j, k < j → j ≤ tr.length → (lossEpisode a (tr.take j)).1.isSome = true) ∧
              sackIsLost a (tr.take k) (sndState a q).una = true ∧
              (sndState a (proj (tr.take k))).una = (sndState a q).una)))) ∨
       (x.seg.firstDataSeq = (sndState a q).una ∧
         ∃ j r m', j < tr.length ∧ tr[j]? = some (.received r m') ∧
           (lossEpisode a (tr.take j)).1.isSome = true ∧
           acksNew a (proj (tr.take j)) r = true ∧
           (sndState a (proj (tr.take (j + 1)))).una = (sndState a q).una ∧
           ∀ i s n, j < i → i < tr.length → tr[i]? = some (.sent s n) →
             retransmits a (proj (tr.take i)) s.seg y = false))) ∨
    (∃ t0 r0, lastSend rto a tr y = some (t0, r0) ∧ (t0 : Rat) + r0 ≤ x.t ∧
      (isProbe a q x.seg = false →
        ∃ k e, k < tr.length ∧ tr[k]? = some e ∧ t0 ≤ e.time ∧
          (match e with | .timerExpired _ => True | _ => False) ∧
          ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
            occupies s.seg y = false ∨ streamSend a (proj (tr.take j)) s.seg = false)) ∨
    (∃ j t n, tr[j]? = some (.wire (.pathMtuReduced t n)) ∧
      (if delayedPathMtuRetry then
        PathMtuRetryCut a (tr.take j) y n ∧
        (inResponse tr j tr.length = true ∨
          (j < tr.length ∧
            ∀ k t' n', j < k → k < tr.length → tr[k]? ≠ some (.wire (.pathMtuConfirmed t' n')))) ∧
        (∀ k z m, j < k → k < tr.length → tr[k]? = some (.sent z m) →
          streamSend a (proj (tr.take k)) z.seg = true → occupies z.seg y = false)
      else
        inResponse tr j tr.length = true ∧
        ∃ s, lastTxOf a tr y = some s ∧ n < s.bytes.length + s.loc.ipOptionSize)) ∨
    (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ (ourSyns q).any (·.isSynAck) = false) ∨
    (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ Reply.synAck ∈ owedReplies a q) ∨
    (∃ k t, k < tr.length ∧ tr[k]? = some (.timerExpired t) ∧
      earliestOutstanding a (proj (tr.take k)) ≠ none ∧
      outstanding (sndState a (proj (tr.take k))) y = true ∧
      ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
        occupies s.seg y = false ∨ streamSend a (proj (tr.take j)) s.seg = false)

/-- Retransmission timing with the selected path-MTU retry rule. Enabling the
profile requires the position to have been outstanding in an oversized packet
at the cut. A later stream transmission of that position uses up the evidence. -/
def RetransmitTimingOkFor (p : RtoProfile) (a : Agreed) (tr : List (Entry Message))
    (delayedPathMtuRetry : Bool) : Prop :=
  ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ => RetransmitTimingAtSend p a pe.1 x delayedPathMtuRetry
    | _ => True

theorem retransmitTimingOkFor_default (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) :
    RetransmitTimingOkFor p a tr false ↔ RetransmitTimingOk p a tr :=
  Iff.rfl

/-- A log with no path-MTU reduction has no entry at any index that is one;
the RFC 1191 §6.4 branch of `RetransmitTimingOk` is then closed. -/
theorem getElem?_ne_pathMtuReduced {tr : List (Entry Message)}
    (h : tr.all (fun e => match e with | .wire (.pathMtuReduced _ _) => false | _ => true) = true)
    (j t n : Nat) : tr[j]? ≠ some (.wire (.pathMtuReduced t n)) := by
  intro hj
  have hm := List.all_eq_true.1 h _ (List.mem_of_getElem? hj)
  simp at hm

/-- A log with no retransmission-timer expiry has no entry at any index that is one;
the go-back-N branch of `RetransmitTimingOk` is then closed. -/
theorem getElem?_ne_timerExpired {tr : List (Entry Message)}
    (h : tr.all (fun e => match e with | .timerExpired _ => false | _ => true) = true)
    (j t : Nat) : tr[j]? ≠ some (.timerExpired t) := by
  intro hj
  have hm := List.all_eq_true.1 h _ (List.mem_of_getElem? hj)
  simp at hm

/- RFC 2018 §5.1, verbatim:

  The use of time-outs as a fall-back mechanism for detecting dropped
  packets is unchanged by the SACK option.  Because the data receiver
  is allowed to discard SACKed data, when a retransmit timeout occurs
  the data sender MUST ignore prior SACK information in determining
  which data to retransmit.
-/

/- RFC 6298 §5, verbatim:

  (5.4) Retransmit the earliest segment that has not been acknowledged
        by the TCP receiver.
-/

/-- RFC 2018 §5.1: "when a retransmit timeout occurs the data sender MUST
ignore prior SACK information in determining which data to retransmit":
after a timeout with outstanding data on a connection where prior SACK
information arrived, until `SND.UNA` reaches the expiry's `SND.NXT` (or a
fresh post-timeout SACK arrives, RFC 6675 §5.1), every retransmitted data
segment must not skip over any un-retransmitted sequence position between
`SND.UNA` and `SEG.SEQ`. -/
def TimeoutResendOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j t, i < j → tr[i]? = some (.timerExpired t) →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    let nxt₀ := (sndState a (proj (tr.take i))).nxt
    ∀ x m, tr[j]? = some (.sent x m) →
      (rxs (proj (tr.take i))).any (fun r => !r.seg.sackValues.isEmpty) = true →
      (∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = []) →
      lt32 (sndState a (proj (tr.take j))).una nxt₀ = true →
      x.seg.data ≠ [] →
      retransmits a (proj (tr.take j)) x.seg x.seg.firstDataSeq = true →
      ∀ z, inRange32 (sndState a (proj (tr.take j))).una
        (x.seg.firstDataSeq - (sndState a (proj (tr.take j))).una).toNat z = true →
        ∃ k y n, i < k ∧ k < j ∧ tr[k]? = some (.sent y n) ∧
          streamSend a (proj (tr.take k)) y.seg = true ∧ occupies y.seg z = true

end TcpProtoSpec
