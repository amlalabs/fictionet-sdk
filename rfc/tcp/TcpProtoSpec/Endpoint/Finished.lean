import TcpProtoSpec.Endpoint.Mandatory

namespace TcpProtoSpec

variable {Message : Type}

/- RFC 9293 §3.10.8, verbatim:

     RETRANSMISSION TIMEOUT

     *  For any state if the retransmission timeout expires on a segment
        in the retransmission queue, send the segment at the front of the
        retransmission queue again, reinitialize the retransmission timer,
        and return.
-/

/-- RFC 9293 §3.10.8: when "the retransmission timeout expires on a segment
in the retransmission queue, send the segment at the front of the
retransmission queue again". In a complete log, after each expiry with
SND.UNA outstanding, a later segment of the stream carries SND.UNA again,
unless that position was acknowledged by the end of the log or the
connection is over. -/
def RetransmittedOnExpiry (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t y, tr[i]? = some (.timerExpired t) → earliestOutstanding a (proj (tr.take i)) = some y →
    (∃ j x m, i < j ∧ tr[j]? = some (.sent x m) ∧ streamSend a (proj (tr.take j)) x.seg = true ∧
      occupies x.seg y = true) ∨
    outstanding (sndState a (proj tr)) y = false ∨ ended (proj tr) = true

/-- In a complete log a probe goes after each expiry of the probes' timer,
unless nothing waits any more or the connection is over. -/
def ProbedOnExpiry (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t, tr[i]? = some (.probeExpired t) →
    (∃ j x m, i < j ∧ tr[j]? = some (.sent x m) ∧ isWindowProbe a (tr.take j) x.seg = true) ∨
    (∃ j, i < j ∧ j ≤ tr.length ∧ windowWaits a (tr.take j) = false) ∨ ended (proj tr) = true

/- RFC 9293 §3.10.1, verbatim:

   CLOSED STATE (i.e., TCB does not exist)

   *  Create a new transmission control block (TCB) to hold connection
      state information.  Fill in local socket identifier, remote
      socket, Diffserv field, security/compartment, and user timeout
      information.  Note that some parts of the remote socket may be
      unspecified in a passive OPEN and are to be filled in by the
      parameters of the incoming SYN segment.  Verify the security and
      Diffserv value requested are allowed for this user, if not, return
      "error: Diffserv value not allowed" or "error: security/
      compartment not allowed".  If passive, enter the LISTEN state and
      return.  If active and the remote socket is unspecified, return
      "error: remote socket unspecified"; if active and the remote
      socket is specified, issue a SYN segment.  An initial send
      sequence number (ISS) is selected.  A SYN segment of the form
      <SEQ=ISS><CTL=SYN> is sent.  Set SND.UNA to ISS, SND.NXT to ISS+1,
      enter SYN-SENT state, and return.
   [...]
   LISTEN STATE

   *  If the OPEN call is active and the remote socket is specified,
      then change the connection from passive to active, select an ISS.
      Send a SYN segment, set SND.UNA to ISS, SND.NXT to ISS+1.  Enter
      SYN-SENT state.
-/

/-- RFC 9293 §3.10.1, §3.10.7.3: an active OPEN in CLOSED or LISTEN ("if active
and the remote socket is specified, issue a SYN segment ... A SYN segment of the
form <SEQ=ISS><CTL=SYN> is sent"; in LISTEN "Send a SYN segment"; or if a peer
`<SYN>` arrives first in SYN-SENT, "enter SYN-RECEIVED, form a SYN,ACK
segment"). In a complete log, after an active OPEN for a remote address that is
valid (MUST-46 refuses the others, `OpenOk`), made while the connection had sent
and processed nothing (`Phase.start`), a SYN segment of this side (`isSyn`) went
out, or the connection is over. -/
def ActiveOpenSentOk (net : Network) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t l r, tr[i]? = some (.user t (.openActive l false r)) → net.remoteInvalid = false →
    phase a (proj (tr.take i)) = .start →
    (∃ j x m, i < j ∧ tr[j]? = some (.sent x m) ∧ x.seg.isSyn = true) ∨ ended (proj tr) = true

/- RFC 9293 §3.10.8, verbatim:

   USER TIMEOUT

   *  For any state if the user timeout expires, flush all queues,
      signal the user "error: connection aborted due to user timeout" in
      general and for any outstanding calls, delete the TCB, enter the
      CLOSED state, and return.
-/

/-- Every ACK of once-sent data has its required RTT sample by the end of
its reaction burst, including the burst at the end of the current log. -/
def PendingRttSamplesOk (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    RttSamplingPossible a tr i j →
    ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t r, tr[k]? = some (.rtt t r)

theorem PendingRttSamplesOk.rttPerRttOk {a : Agreed} {tr : List (Entry Message)}
    (h : PendingRttSamplesOk a tr) : RttPerRttOk a tr :=
  fun i j s n x m hij _ => h i j s n x m hij

/-- `PendingRttSamplesOk` for a connection that may have opened from a SYN
cookie (RFC 4987 §3.6): the same rule, except that the <SYN,ACK> of a cookie
connection (`cookie = true`) owes no measurement, as in `RttPerRttOkWith`. -/
def PendingRttSamplesOkWith (cookie : Bool) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i j s n x m, i < j → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
    (cookie = false ∨ s.seg.header.flags.syn = false) →
    streamSend a (proj (tr.take i)) s.seg = true → sentOnce a (tr.take j) i s →
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj (tr.take j))) y = true ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
    RttSamplingPossible a tr i j →
    ∃ k, i < k ∧ k < reactionEnd tr j ∧ ∃ t r, tr[k]? = some (.rtt t r)

/-- `PendingRttSamplesOk` gives the rule with any cookie flag. -/
theorem PendingRttSamplesOk.withCookie {a : Agreed} {tr : List (Entry Message)}
    (h : PendingRttSamplesOk a tr) (cookie : Bool) : PendingRttSamplesOkWith cookie a tr :=
  fun i j s n x m hij hs hx _ => h i j s n x m hij hs hx

/-- Without a cookie the rule is `PendingRttSamplesOk`. -/
theorem pendingRttSamplesOkWith_false_iff (a : Agreed) (tr : List (Entry Message)) :
    PendingRttSamplesOkWith false a tr ↔ PendingRttSamplesOk a tr :=
  ⟨fun h i j s n x m hij hs hx => h i j s n x m hij hs hx (Or.inl rfl),
    fun h => h.withCookie false⟩

theorem PendingRttSamplesOkWith.rttPerRttOkWith {cookie : Bool} {a : Agreed}
    {tr : List (Entry Message)} (h : PendingRttSamplesOkWith cookie a tr) :
    RttPerRttOkWith cookie a tr :=
  fun i j s n x m hij _ => h i j s n x m hij

/-- No mandatory next-entry report, congestion/RTT record, or deletion is left
pending at the end of a finished endpoint log (`CloseReportOk` MUST-12,
`UrgentReportOk` MUST-32, `IcmpOk` MUST-47, `CloseCallOk` §3.10.4, `R2Ok`
§3.8.3, `LossRecoveryOk` RFC 5681 §4.3, `RttPerRttOk` RFC 6298 §3, and user
timeout expiry RFC 9293 §3.10.8). With `cookie` the RTT rule is
`PendingRttSamplesOkWith`: a cookie <SYN,ACK> owes no sample. -/
def NoPendingEndpointObligations (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (reopened : Bool := false) (cookie : Bool := false) : Prop :=
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .reset → i + 1 < tr.length) ∧
  (∀ i t c, tr[i]? = some (.wire (.closed t c)) →
    (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) →
    i + 1 < tr.length) ∧
  (∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
    let p := proj (tr.take i)
    phase a (p ++ [.received x]) = .synchronized → (peerFinSeq a p).isNone = true →
    let consumed := (receivedStream (tr.take i)).length
    ∀ uOff, rxUrgentOffset a p x = some uOff → consumed < uOff →
    (match rcvUpOffset a p with
     | none => true
     | some v => decide (v ≤ consumed) || decide (v < uOff)) = true →
    ∃ k t n, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.report t (.urgent n)) ∧
      n = uOff - consumed) ∧
  (∀ i t e, tr[i]? = some (.icmp t e) → e.soft = true →
    e.seqInFlight a (proj (tr.take i)) = true → reportsOn cfg (tr.take i) = true →
    i + 1 < tr.length) ∧
  (∀ i t, tr[i]? = some (.user t .close) →
    connectionLive a (tr.take i) reopened = true →
    (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
    i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length)) ∧
  (∀ i t, tr[i]? = some (.timerExpired t) →
    ∀ y, earliestRtoPosition a (tr.take i) = some y →
    ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 → r2ReachedAtTimeout a (tr.take i) y t r2 = true →
    probesAnswered a (proj (tr.take i)) = false →
    i + 1 < tr.length) ∧
  (∀ i t, tr[i]? = some (.probeExpired t) →
    ∀ r2, (windowThresholds cfg (tr.take i)).2 = some r2 →
    windowProbesReached a (tr.take (i + 1)) t r2 = true →
    windowProbesAnswered a (tr.take i) = false →
    i + 1 < tr.length) ∧
  (∀ i t y, tr[i]? = some (.lossDetected t y) →
    (lossEpisode a (tr.take i)).1 = none →
    ∃ k t' c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss) ∧
  (∀ i x m, tr[i]? = some (.received x m) →
    repairs a (tr.take i) x = true →
    ∃ k t c, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t c) ∧
      c.cwnd ≤ c.ssthresh) ∧
  (∀ i t y, tr[i]? = some (.lossDetected t y) →
    let p := proj (tr.take i)
    let ep := lossEpisode a (tr.take i)
    ((ep.1.isSome ∧ 1 < sendCount a p y) ∨
      (ep.1.isNone ∧ ∃ w, ep.2 = some w ∧ le32 w.start y = true ∧ lt32 y w.windowEnd = true)) →
    ∃ k t' c pc, i < k ∧ k < reactionEnd tr i ∧ tr[k]? = some (.congestion t' c) ∧
      congestionNow (tr.take i) = some pc ∧
      (c.cwnd < pc.cwnd ∨ pc.cwnd ≤ c.smss) ∧ (c.ssthresh < pc.ssthresh ∨ pc.ssthresh ≤ 2 * c.smss) ∧
      c.cwnd ≤ (if cubicOn (tr.take i) then c.ssthresh else max (pc.cwnd / 2) c.smss) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a p) c.smss) ∧
  PendingRttSamplesOkWith cookie a tr ∧
  (∀ i t, (tr[i]? = some (.timerExpired t) ∨ tr[i]? = some (.probeExpired t)) →
    userTimeoutExpiredAt a (tr.take i) t = true →
    i + 2 < tr.length) ∧
  (∀ i t, tr[i]? = some (.wire (.closed t .timeout)) →
    userTimeoutExpiredAt a (tr.take i) t = true →
    ∃ k t', tr[k]? = some (.report t' .userTimeout) ∧
      (inResponse tr i k = true ∨
        ∃ j te, j < i ∧ (tr[j]? = some (.timerExpired te) ∨ tr[j]? = some (.probeExpired te)) ∧
          inResponse tr j i = true ∧ inResponse tr j k = true))

/-- A complete endpoint log, with nothing left to do: correct, its protocol
log finished (`TcpProtoSpec.ValidFinishedTrace`), no mandatory end-of-log
report or deletion left pending (`NoPendingEndpointObligations`), the
application's CLOSE and ABORT carried out, every expiry of the retransmission
timer and of the probes' timer answered, and the SYN of an active OPEN sent (`ActiveOpenSentOk`). -/
def EndpointFinished {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) (cookie : Bool := false) : Prop :=
  EndpointTrace cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie ∧
  ValidFinishedTrace cfgOf secret net tolPpm a (proj tr) ∧
  NoPendingEndpointObligations cfg a tr reopened cookie ∧
  (tr.any Entry.closeCall = true → (ourFinSeq (proj tr)).isSome = true ∨ ended (proj tr) = true) ∧
  (tr.any Entry.abortCall = true → ended (proj tr) = true) ∧
  RetransmittedOnExpiry a tr ∧ ProbedOnExpiry a tr ∧ ActiveOpenSentOk net a tr

end TcpProtoSpec
