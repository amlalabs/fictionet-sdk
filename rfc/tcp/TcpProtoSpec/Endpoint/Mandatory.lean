import TcpProtoSpec.Endpoint.AbortAndOpen
import TcpProtoSpec.Endpoint.HostOpen
import TcpProtoSpec.Endpoint.IpInterface
import TcpProtoSpec.Endpoint.KeepAlive
import TcpProtoSpec.Endpoint.ReceiveData
import TcpProtoSpec.Endpoint.RttSampling

namespace TcpProtoSpec

variable {Message : Type}

/-! ## The MUST rules together -/

/- RFC 9293 §3.8.6.2.1 (MUST-38) and §3.8.6.2.2 (MUST-39):
   RFC 9293 mandates SWS avoidance on both sender (MUST-38) and receiver
   (MUST-39), while presenting the concrete algorithms as recommended /
   suggested (`SenderSwsOk` and `ReceiverSwsOk` in `EndpointRecommended`).
   In `EndpointTrace`, `WindowUpdateBackedOk` enforces the minimal receiver
   window-update discipline (RFC 5681 §4.2). -/

/- RFC 9293 §3.6, verbatim:

  If the local TCP connection is closed by the remote side due to a FIN
  or RST received from the remote side, then the local application MUST
  be informed whether it closed normally or was aborted (MUST-12).
-/

/-- Reverse soundness of upward `Report` entries (RFC 9293 §§3.6 MUST-12,
3.8.3 MUST-20, 3.8.5 MUST-32/33, 3.9.1.8 MUST-47, 3.10.4, 3.10.8):
every `.report t r` must be backed by the corresponding qualifying event:
* `.closedNormally`: in the response to `.wire (.closed _ .finished)`, `.timeWaitDone` or `.handOff`, or to a
  peer `.reset` taken in TIME-WAIT;
* `.aborted`: in the response to a peer `.reset` taken in another state, `.wire (.closed _ .abort)`,
  `.wire (.closed _ .timeout)`, `.user _ .abort`, or `.reclaimed`;
* `.refused`: in the response to a peer `.reset` taken in SYN-RECEIVED;
* `.closing`: in the response to `.user _ .close` in `Phase.start` or `.synSent` with queued data;
* `.urgent n`: in the immediate reaction burst of a qualifying urgent arrival with `n = uOff - consumed`;
* `.icmp ipv6 typ code`: in the response to a matching non-Source-Quench in-flight `.icmp` event;
* `.excessiveRetransmission`: only when R1 has been reached on an outstanding position with probes unanswered;
* `.userTimeout`: in the response to a user-timeout expiry or user-timeout close;
* `.abandoned n`: application report telling the user that queued SEND octets
  were dropped when a passively opened SYN-RECEIVED connection returned to
  LISTEN — in the response to either a peer segment returning to LISTEN
  (`.received x m` with `x.d.action = .toListen`: peer `<RST>` or in-window
  `<SYN>`) or a passive return-to-LISTEN wire close (`.wire (.closed tc c)`
  with `c = .hardIcmp true` or `c = .toListenTimeout`), while its SENDs are
  queued (`0 < queued`), with `n` at least as many octets as are queued (`n`
  accumulates across earlier such connections on the same listener whose report
  the user has not yet taken). -/
def ReportSoundOk (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ i t (r : Report), tr[i]? = some (Entry.report t r) →
    match r with
    | .closedNormally =>
      (∃ j tc c, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
        (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff)) ∨
      (∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset ∧
        timeWait a (proj (tr.take j)) = true)
    | .aborted =>
      (∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset ∧
        timeWait a (proj (tr.take j)) = false) ∨
      (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .abort))) ∨
      (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .timeout))) ∨
      (∃ j tu, inResponse tr j i = true ∧ tr[j]? = some (.user tu .abort)) ∨
      (∃ j trc, inResponse tr j i = true ∧ tr[j]? = some (.reclaimed trc))
    | .refused =>
      ∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset ∧
        phase a (proj (tr.take j)) = .synReceived
    | .closing =>
      ∃ j tu, inResponse tr j i = true ∧ tr[j]? = some (.user tu .close) ∧
        (phase a (proj (tr.take j)) = .start ∨ phase a (proj (tr.take j)) = .synSent) ∧
        0 < queued a (tr.take j)
    | .urgent n =>
      ∃ j x m, j < i ∧ i < reactionEnd tr j ∧ tr[j]? = some (.received x m) ∧
        x.d.action = .process ∧
        let p := proj (tr.take j)
        phase a (p ++ [.received x]) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
        let consumed := (receivedStream (tr.take j)).length
        ∃ uOff, rxUrgentOffset a p x = some uOff ∧ consumed < uOff ∧
          (match rcvUpOffset a p with
           | none => true
           | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
          n = uOff - consumed
    | .icmp ipv6 typ code =>
      ∃ j ti e, inResponse tr j i = true ∧ tr[j]? = some (.icmp ti e) ∧
        e.ipv6 = ipv6 ∧ e.type = typ ∧ e.code = code ∧
        e.sourceQuench = false ∧ e.seqInFlight a (proj (tr.take j)) = true
    | .excessiveRetransmission =>
      (∃ y, (outstanding (sndState a (proj (tr.take i))) y = true ∨
            earliestRtoPosition a (tr.take i) = some y) ∧
        reached a (tr.take i) y t (thresholds cfg a (tr.take i) y).1 = true ∧
        probesAnswered a (proj (tr.take i)) = false) ∨
      (windowWaits a (tr.take i) = true ∧ windowProbesAnswered a (tr.take i) = false ∧
        windowProbesReached a (tr.take i) t (windowThresholds cfg (tr.take i)).1 = true)
    | .userTimeout =>
      (∃ j te, inResponse tr j i = true ∧
        (tr[j]? = some (.timerExpired te) ∨ tr[j]? = some (.probeExpired te)) ∧
        userTimeoutExpiredAt a (tr.take j) te = true) ∨
      (∃ j tc, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc .timeout)) ∧
        userTimeoutExpiredAt a (tr.take j) tc = true)
    | .abandoned n =>
      (∃ j x m, inResponse tr j i = true ∧ tr[j]? = some (.received x m) ∧
        x.d.action = .toListen ∧
        0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n) ∨
      (∃ j tc c, inResponse tr j i = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
        (c = .hardIcmp true ∨ c = .toListenTimeout) ∧
        0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n)

/- RFC 9293 §3.4.1, verbatim:

  A TCP implementation MUST use the above type of "clock" for clock-
  driven selection of initial sequence numbers (MUST-8), and SHOULD
  generate its initial sequence numbers with the expression:

     ISN = M + F(localip, localport, remoteip, remoteport, secretkey)
-/

/- RFC 9293 §3.4.1, verbatim:

  When new connections are
  created, an initial sequence number (ISN) generator is employed that
  selects a new 32-bit ISN.
-/

/-- The entry creates the connection: an active OPEN, or a SYN that LISTEN takes. -/
def Entry.creates : Entry Message → Bool
  | .user _ (.openActive ..) => true
  | .received x _ => x.seg.isInitialSyn && x.d.action == .process
  | _ => false

/-- The first SYN carries a number that the clock shows from the connection's creation to the send. -/
def IsnShown (net : Network) (cfg : LocalConfig) (a : Agreed) (tr : List (Entry Message)) (x : Tx) : Prop :=
  x.seg.header.flags.syn = true → (sndState a (proj tr)).iss = none →
    ∃ e ∈ tr, e.creates = true ∧ ∃ chosen, e.time ≤ chosen / 1000 ∧ chosen / 1000 ≤ x.t ∧ x.seg.header.seq =
      UInt32.ofNat (cfg.isnClock chosen + cfg.isnOffset net x.seg.header.srcPort x.seg.header.dstPort)

/-- MUST-8, read as binding the ISS itself:
"clock-driven selection of initial sequence numbers" means the first SYN
(or SYN,ACK) of a connection that did not reopen from TIME-WAIT carries
ISS = M(t) + F(conn), M the ISN clock (`LocalConfig.isnClock`, of the type
`IsnClockOk` states) and F the keyed offset (`LocalConfig.isnOffset`,
`IsnKeyedOk`): `IsnShown`. A connection reopened from TIME-WAIT keeps
the MAY-2 rule (`ReopenIsnOk`: an ISS larger than the old connection's). -/
def IsnClockDrivenOk (net : Network) (cfg : LocalConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) : Prop :=
  reopened = false → ∀ pe ∈ prefixes tr, match pe.2 with
    | .sent x _ => IsnShown net cfg a pe.1 x
    | _ => True

/-- A non-send entry leaves all initial sequence choices unchanged. -/
theorem IsnClockDrivenOk.snoc_nonSend
    {net : Network} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry Message)} {e : Entry Message} {reopened : Bool}
    (h : IsnClockDrivenOk net cfg a tr reopened) (notSent : ∀ x m, e ≠ .sent x m) :
    IsnClockDrivenOk net cfg a (tr ++ [e]) reopened := by
  intro fresh pe member
  rw [prefixes_append_singleton, List.mem_append] at member
  rcases member with old | new
  · exact h fresh pe old
  · simp only [List.mem_singleton] at new
    subst pe
    cases e <;> dsimp only
    exact (notSent _ _ rfl).elim

/-- Host-scoped relaxation of `IsnClockDrivenOk`: the first SYN (or SYN,ACK)
of a fresh/passive connection opened directly from a completed TIME-WAIT hand-off
(`handedOff = true`) selects an ISS larger than the old connection's (`ReopenIsnOk`,
RFC 9293 §3.6.1 MAY-2) rather than the un-clamped ISN formula; that of a
connection opened from a SYN cookie (`cookie = true`) carries the cookie
("they encode most of the state ... into the sequence number transmitted on
the SYN-ACK", RFC 4987 §3.6), so it is not clock-driven. Standalone traces
and other connections default to `handedOff = false` and `cookie = false`,
keeping `IsnClockDrivenOk`. -/
def IsnClockDrivenOkWith (handedOff cookie : Bool) (net : Network) (cfg : LocalConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) : Prop :=
  handedOff = false → cookie = false → IsnClockDrivenOk net cfg a tr reopened

theorem isnClockDrivenOkWith_false_iff (net : Network) (cfg : LocalConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) :
    IsnClockDrivenOkWith false false net cfg a tr reopened ↔
      IsnClockDrivenOk net cfg a tr reopened :=
  ⟨fun h => h rfl rfl, fun h _ _ => h⟩

/-- A non-send entry leaves all initial sequence choices unchanged under `IsnClockDrivenOkWith`. -/
theorem IsnClockDrivenOkWith.snoc_nonSend
    {handedOff cookie : Bool} {net : Network} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry Message)} {e : Entry Message} {reopened : Bool}
    (h : IsnClockDrivenOkWith handedOff cookie net cfg a tr reopened)
    (notSent : ∀ x m, e ≠ .sent x m) :
    IsnClockDrivenOkWith handedOff cookie net cfg a (tr ++ [e]) reopened :=
  fun hf hc => (h hf hc).snoc_nonSend notSent

/-- A correct endpoint log: its protocol log is a `TcpProtoSpec.ValidTrace`,
and the endpoint's values and observations meet the MUST rules above. -/
def EndpointTrace {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool := false)
    (staleOffer : Nat → List (Option Bool) := fun _ => [])
    (handedOff : Bool := false) (cookie : Bool := false) : Prop :=
  ShapeOk tr ∧ EntryTimesOk tr ∧ cfg.Valid ∧
  (cfgOf secret).timestampsForNew = cfg.timestampsForNew ∧
  ValidTrace cfgOf secret net tolPpm a (proj tr) ∧
  RttClearOk cfg.rto a tr ∧
  (RetransmitTimingOkFor cfg.rto a tr (cfgOf secret).delayedPathMtuRetry ∧ TimerExpiryOk cfg.rto a tr) ∧
  TimeoutResendOk a tr ∧
  RttSamplesOk a tr ∧ RttPerRttOkWith cookie a tr ∧
  R1Ok cfg a tr ∧ R2Ok cfg a tr ∧ TimeoutCloseOk cfg a tr ∧ KeepAliveOk cfg a tr ∧
  CongestionRecordsOk (cfgOf secret) cfg.rto net a tr ∧ CaPerRttOk a tr ∧ CwndBoundOk a tr ∧ EceTimerOk cfg.rto a tr ∧
  EcnResponseOk a tr ∧ CwndReducedOk a tr ∧
  CloseReportOk a tr ∧ UrgentReportOk a tr ∧ SendUrgentOk a tr ∧ WindowUpdateBackedOk a tr ∧
  UserCallsStateOk a tr reopened ∧
  OpenOk net tr ∧ PushOk cfg a tr ∧ (IcmpOk cfg a tr ∧ IcmpPathMtuOk (cfgOf secret) a tr) ∧
  IpFieldsOk cfg tr ∧ LossRecoveryOk a tr cfg.rto ∧ LocalAddressOk tr ∧ ReturnRouteFromOptionOk tr ∧
  SendDataOk a tr ∧ SendAfterCloseOk tr ∧ FinAfterCloseOk a tr ∧ AbortCallOk tr ∧ ReceiveDataOk a tr ∧
  AbortCloseOk net (cfgOf secret) a tr (if (cfgOf secret).keepAliveAbortRst then some cfg else none) ∧
    RefusedOk net a tr reopened ∧ CloseCallOk a tr reopened ∧
  LossDetectedOk a tr ∧ SynRequiresOpenOk a tr reopened ∧ UserTimeoutOk a tr ∧ ReportSoundOk cfg a tr ∧
  TimestampOfferOkWith staleOffer a tr reopened ∧
  ChallengeThrottleOk (cfgOf secret) cfg a tr ∧
    IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a tr reopened ∧
  OrphanCloseOk cfg a tr

end TcpProtoSpec
