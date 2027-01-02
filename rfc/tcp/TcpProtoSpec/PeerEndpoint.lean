import TcpProtoSpec.PeerLog

/-!
# The passive side's endpoint rules are satisfiable

`EndpointSatisfiable.wit` is the active side's whole connection with its
application. Here is the passive side's (`PeerLog.peerWit`): the
application opens passively; the active side's <SYN> is taken in LISTEN and
answered with a <SYN,ACK>; "hello" arrives, establishing the connection,
and is acknowledged within 500 ms; the application SENDs "world!", which
goes out with PSH (MUST-61) and is acknowledged; RECEIVE returns "hello";
the active side's FIN arrives (CLOSE-WAIT) and is acknowledged; the
application CLOSEs, the FIN goes out after all its data (LAST-ACK); its
acknowledgment arrives, the connection is deleted at once (RFC 9293
§3.10.7.4) and the application told it closed normally (MUST-12). Each
segment sent once and acknowledged gives an RTT measurement (RFC 6298 §3),
and the congestion window is set when the connection is established
(RFC 5681 §3.1).

It meets every MUST rule of `EndpointTrace` (`peerWit_valid`) and is
`EndpointFinished` (`peerWit_finished`). Doing nothing at the passive side's
own steps is rejected: a CLOSE in CLOSE-WAIT with no FIN after it
(`close_wait_silent_not_finished`), and the end of the log left in LAST-ACK
after the FIN is acknowledged (`Deletion.lastAck_silent_not_finished`).
-/

namespace TcpProtoSpec.PeerEndpoint

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.EndpointSatisfiable
  TcpProtoSpec.HandshakeRun TcpProtoSpec.PeerLog

theorem peerWit_length : peerWit.length = 20 := rfl

theorem peerWit_prefixes : prefixes peerWit =
    [([], ((.user 0 (.openPassive none)) : Entry Unit)),
     (peerWit.take 1, ((.received synTaken peerRecvMore) : Entry Unit)),
     (peerWit.take 2, ((.sent synAckSent peerSendMore) : Entry Unit)),
     (peerWit.take 3, ((.received helloTaken peerRecvMore) : Entry Unit)),
     (peerWit.take 4, ((.rtt 12 6) : Entry Unit)),
     (peerWit.take 5, ((.congestion 12 cwnd0) : Entry Unit)),
     (peerWit.take 6, ((.sent helloAckSent peerSendMore) : Entry Unit)),
     (peerWit.take 7, ((.user 21 (.send world6 false true)) : Entry Unit)),
     (peerWit.take 8, ((.sent worldSent peerSendMore) : Entry Unit)),
     (peerWit.take 9, ((.received worldAckTaken peerRecvMore) : Entry Unit)),
     (peerWit.take 10, ((.rtt 23 2) : Entry Unit)),
     (peerWit.take 11, ((.user 24 (.receive hello5)) : Entry Unit)),
     (peerWit.take 12, ((.received finTaken peerRecvMore) : Entry Unit)),
     (peerWit.take 13, ((.sent finAckSent peerSendMore) : Entry Unit)),
     (peerWit.take 14, ((.user 45 .close) : Entry Unit)),
     (peerWit.take 15, ((.sent peerFinSent peerSendMore) : Entry Unit)),
     (peerWit.take 16, ((.received lastAckTaken peerRecvMore) : Entry Unit)),
     (peerWit.take 17, ((.rtt 52 2) : Entry Unit)),
     (peerWit.take 18, ((.wire (.closed 52 .finished)) : Entry Unit)),
     (peerWit.take 19, ((.report 52 .closedNormally) : Entry Unit))] := rfl

theorem q0 : peerWit[0]? = some ((.user 0 (.openPassive none)) : Entry Unit) := rfl
theorem q1 : peerWit[1]? = some ((.received synTaken peerRecvMore) : Entry Unit) := rfl
theorem q2 : peerWit[2]? = some ((.sent synAckSent peerSendMore) : Entry Unit) := rfl
theorem q3 : peerWit[3]? = some ((.received helloTaken peerRecvMore) : Entry Unit) := rfl
theorem q4 : peerWit[4]? = some ((.rtt 12 6) : Entry Unit) := rfl
theorem q5 : peerWit[5]? = some ((.congestion 12 cwnd0) : Entry Unit) := rfl
theorem q6 : peerWit[6]? = some ((.sent helloAckSent peerSendMore) : Entry Unit) := rfl
theorem q7 : peerWit[7]? = some ((.user 21 (.send world6 false true)) : Entry Unit) := rfl
theorem q8 : peerWit[8]? = some ((.sent worldSent peerSendMore) : Entry Unit) := rfl
theorem q9 : peerWit[9]? = some ((.received worldAckTaken peerRecvMore) : Entry Unit) := rfl
theorem q10 : peerWit[10]? = some ((.rtt 23 2) : Entry Unit) := rfl
theorem q11 : peerWit[11]? = some ((.user 24 (.receive hello5)) : Entry Unit) := rfl
theorem q12 : peerWit[12]? = some ((.received finTaken peerRecvMore) : Entry Unit) := rfl
theorem q13 : peerWit[13]? = some ((.sent finAckSent peerSendMore) : Entry Unit) := rfl
theorem q14 : peerWit[14]? = some ((.user 45 .close) : Entry Unit) := rfl
theorem q15 : peerWit[15]? = some ((.sent peerFinSent peerSendMore) : Entry Unit) := rfl
theorem q16 : peerWit[16]? = some ((.received lastAckTaken peerRecvMore) : Entry Unit) := rfl
theorem q17 : peerWit[17]? = some ((.rtt 52 2) : Entry Unit) := rfl
theorem q18 : peerWit[18]? = some ((.wire (.closed 52 .finished)) : Entry Unit) := rfl
theorem q19 : peerWit[19]? = some ((.report 52 .closedNormally) : Entry Unit) := rfl
theorem qnone (i : Nat) (h : 20 ≤ i) : peerWit[i]? = none :=
  List.getElem?_eq_none (by rw [peerWit_length]; exact h)

/-- Split `h : peerWit[i]? = some e` into the entries `peerWit` holds. -/
macro "peer_at" i:ident h:ident : tactic => `(tactic| (
  have hlt := (List.getElem?_eq_some_iff.1 $h).1
  rw [peerWit_length] at hlt
  rcases (show $i:ident = 0 ∨ $i:ident = 1 ∨ $i:ident = 2 ∨ $i:ident = 3 ∨ $i:ident = 4 ∨ $i:ident = 5 ∨ $i:ident = 6 ∨ $i:ident = 7 ∨ $i:ident = 8 ∨ $i:ident = 9 ∨ $i:ident = 10 ∨ $i:ident = 11 ∨ $i:ident = 12 ∨ $i:ident = 13 ∨ $i:ident = 14 ∨ $i:ident = 15 ∨ $i:ident = 16 ∨ $i:ident = 17 ∨ $i:ident = 18 ∨ $i:ident = 19 by omega) with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
  rw [hi] at $h:ident <;>
  simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, Option.some.injEq, reduceCtorEq, Entry.sent.injEq, Entry.received.injEq,
    Entry.user.injEq, Entry.wire.injEq, Entry.report.injEq, Entry.rtt.injEq, Entry.congestion.injEq,
    Entry.timerExpired.injEq, Entry.icmp.injEq, Entry.lossDetected.injEq, Event.closed.injEq,
    and_false, false_and] at $h:ident <;>
  subst hi <;>
  try (exfalso; omega)))

/-- A rule over the prefixes of `peerWit`, one entry at a time. -/
macro "peer_rule" : tactic => `(tactic| (
  rw [peerWit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals decide +kernel))

theorem peerWit_times : EntryTimesOk peerWit := by
  intro i j hij x y hx hy
  have := (List.getElem?_eq_some_iff.1 hy).1
  rw [peerWit_length] at this
  peer_at i hx <;> peer_at j hy <;> (try subst hx) <;> (try subst hy) <;> first | omega | decide +kernel

theorem peerWit_closeReport : CloseReportOk peerAgreed peerWit := by
  intro i hi
  rw [peerWit_length] at hi
  constructor
  · intro x m h
    peer_at i h
    all_goals (obtain ⟨rfl, rfl⟩ := h; intro ha; exact absurd ha (by decide +kernel))
  · intro t c h hc
    peer_at i h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨19, 52, by decide +kernel, rfl⟩

theorem peerWit_rttClear : RttClearOk ecfg.rto peerAgreed peerWit := by
  unfold RttClearOk
  peer_rule

theorem peerWit_retransmitTiming : RetransmitTimingOk ecfg.rto peerAgreed peerWit := by
  unfold RetransmitTimingOk
  rw [peerWit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals
    intro _ y hy
    rw [retransmits_none _ _ _ (by decide +kernel) y] at hy
    cases hy

theorem peerWit_timerExpiry : TimerExpiryOk ecfg.rto peerAgreed peerWit := by
  unfold TimerExpiryOk
  peer_rule

theorem peerWit_timeoutResend : TimeoutResendOk peerAgreed peerWit := by
  intro i j t _ h
  peer_at i h

/-- The three RTT measurements: the <SYN,ACK>, "world!" and the FIN, each
sent once and acknowledged, measured on the arrival of its acknowledgment. -/
theorem peerWit_rttSamples : RttSamplesOk peerAgreed peerWit := by
  intro k t r h
  peer_at k h
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨3, helloTaken, peerRecvMore, by decide, rfl, rfl, by decide +kernel, Or.inl ⟨2, synAckSent, peerSendMore,
      by decide, rfl, by decide +kernel, ⟨5000, by decide +kernel⟩, rfl, ?_⟩⟩
    intro j hj hji z m hz hs
    have hj3 : j < 3 := hj
    have hz' : peerWit[j]? = some (.sent z m) := by
      rw [List.getElem?_take_of_lt hj3] at hz
      exact hz
    peer_at j hz'
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨9, worldAckTaken, peerRecvMore, by decide, rfl, rfl, by decide +kernel, Or.inl ⟨8, worldSent, peerSendMore,
      by decide, rfl, by decide +kernel, ⟨5001, by decide +kernel⟩, rfl, ?_⟩⟩
    intro j hj hji z m hz hs
    have hj9 : j < 9 := hj
    have hz' : peerWit[j]? = some (.sent z m) := by
      rw [List.getElem?_take_of_lt hj9] at hz
      exact hz
    peer_at j hz'
    all_goals
      obtain ⟨rfl, rfl⟩ := hz'
      exact fun y hy _ => forall_occupies _ (fun y => occupies _ y = false) (by decide +kernel) y hy
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨16, lastAckTaken, peerRecvMore, by decide, rfl, rfl, by decide +kernel, Or.inl ⟨15, peerFinSent, peerSendMore,
      by decide, rfl, by decide +kernel, ⟨5007, by decide +kernel⟩, rfl, ?_⟩⟩
    intro j hj hji z m hz hs
    have hj16 : j < 16 := hj
    have hz' : peerWit[j]? = some (.sent z m) := by
      rw [List.getElem?_take_of_lt hj16] at hz
      exact hz
    peer_at j hz'
    all_goals
      obtain ⟨rfl, rfl⟩ := hz'
      exact fun y hy _ => forall_occupies _ (fun y => occupies _ y = false) (by decide +kernel) y hy

/-- Every segment sent once and acknowledged is measured: the <SYN,ACK> at
4, "world!" at 10, the FIN at 17. -/
theorem peerWit_rttPerRtt : RttPerRttOk peerAgreed peerWit := by
  intro i j s n x m hij hj hs hx _ _ hex _
  peer_at i hs <;> peer_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals
    first
    | (refine ⟨4, by decide, ?_, _, _, rfl⟩; decide +kernel)
    | (refine ⟨10, by decide, ?_, _, _, rfl⟩; decide +kernel)
    | (refine ⟨17, by decide, ?_, _, _, rfl⟩; decide +kernel)

/-- No two segments `peerWit` sends occupy a common position. -/
theorem peerWit_r1 : R1Ok ecfg peerAgreed peerWit := by
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y hij hx hz _ hox _ hoz
  peer_at i hx <;> peer_at j hz
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals obtain ⟨rfl, rfl⟩ := hz
  all_goals
    exact absurd ⟨y, hox, hoz⟩ (no_occupied _ (fun y => occupies _ y = true) (by decide +kernel))

theorem peerWit_r2 : R2Ok ecfg peerAgreed peerWit := by
  refine ⟨?_, ?_, ?_, fun _ _ _ sent probe => (by
      rw [isWindowProbe_of_noWindowProbes (by decide +kernel) sent] at probe; cases probe),
    fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
  · intro j z n hz _ y _ hout
    peer_at j hz
    all_goals obtain ⟨rfl, rfl⟩ := hz
    all_goals
      first
      | rw [not_outstanding_of_none _ (by decide +kernel)] at hout
      | rw [not_outstanding_of_eq _ (by decide +kernel)] at hout
    all_goals cases hout
  · intro i t h
    peer_at i h
  · have noRetry : ∀ pe ∈ prefixes peerWit, match pe.2 with
        | .sent tx _ => retryAckForm peerAgreed (proj pe.1) tx.seg (owedReplies peerAgreed (proj pe.1)) = false
        | _ => True := by peer_rule
    intro pe member
    have silent := noRetry pe member
    cases entry : pe.2 with
    | sent tx more =>
      rw [entry] at silent
      simp [RetryAckThresholdOk, silent]
    | _ => trivial

theorem peerWit_timeoutClose : TimeoutCloseOk ecfg peerAgreed peerWit := by
  intro i t c hc h
  rcases hc with rfl | rfl <;> peer_at i h

theorem peerWit_keepAlive : KeepAliveOk ecfg peerAgreed peerWit := by
  unfold KeepAliveOk
  peer_rule

theorem peerWit_congestion : CongestionRecordsOk (peerCfgOf 0) ecfg.rto peerNet peerAgreed peerWit := by
  unfold CongestionRecordsOk CongestionStepOk
  refine ⟨?_, fun i t h => by peer_at i h, ?_, fun i t n h => by peer_at i h⟩
  · peer_rule
  · intro i x m h _ hrec
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hrec (by decide +kernel)

/-- The sums of `CaPerRttOk` are all zero. -/
theorem peerWit_caPerRtt : CaPerRttOk peerAgreed peerWit := by
  intro i j s n x m hij hs hx _ _
  peer_at i hs <;> peer_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals exact Nat.le_trans (Nat.le_of_eq (by decide +kernel)) (Nat.zero_le _)

theorem peerWit_cwndBound : CwndBoundOk peerAgreed peerWit := by
  unfold CwndBoundOk
  peer_rule

theorem peerWit_eceTimer : EceTimerOk ecfg.rto peerAgreed peerWit := by
  refine ⟨?_, ?_⟩
  · intro i x m h _ hece
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)
  · intro i x m h _ hece
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)

theorem peerWit_ecnResponse : EcnResponseOk peerAgreed peerWit := by
  intro i x m pc h _ hece
  peer_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact absurd hece (by decide +kernel)

theorem peerWit_cwndReduced : CwndReducedOk peerAgreed peerWit := by
  refine ⟨?_, fun i t h => by peer_at i h, ?_, fun i t h => by peer_at i h⟩
  · intro i t c pc h hpc
    peer_at i h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hpc (ne_some_of_isNone (by decide +kernel) pc)
  · intro i x m pc h _ hece
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by decide +kernel)

theorem peerWit_urgentReport : UrgentReportOk peerAgreed peerWit := by
  intro i x m h _ _ _ _ _ _ uOff hu
  peer_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact absurd hu (ne_some_of_isNone (by decide +kernel) uOff)

theorem peerWit_sendUrgent : SendUrgentOk peerAgreed peerWit := by
  unfold SendUrgentOk
  rw [peerWit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (intro _ _ _ iss _; rfl)

theorem peerWit_windowUpdateBacked : WindowUpdateBackedOk peerAgreed peerWit := by
  intro i x m h _ hba _ h0
  peer_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals first
    | exact absurd hba (by decide +kernel)
    | exact absurd h0 (by decide +kernel)

theorem peerWit_userCallsState : UserCallsStateOk peerAgreed peerWit := by
  unfold UserCallsStateOk
  peer_rule

/-- The passive OPEN names no local address and no remote one; no active
OPEN is made. -/
theorem peerWit_open : OpenOk peerNet peerWit := by
  refine ⟨?_, fun i t c e h => by peer_at i h⟩
  intro i t c h
  peer_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (rintro l (⟨b, r, h⟩ | h) <;> cases h)
    | (intro b r h; cases h; done)
    | (intro l b r h; cases h)

theorem peerWit_push : PushOk ecfg peerAgreed peerWit := by
  intro _
  peer_rule

theorem peerWit_icmp : IcmpOk ecfg peerAgreed peerWit := by
  refine ⟨fun i t c h => by peer_at i h, fun i t e h => by peer_at i h⟩

theorem peerWit_ipFields : IpFieldsOk ecfg peerWit := by
  unfold IpFieldsOk
  rw [peerWit_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals
    split
    · next r hr => exact absurd hr (ne_some_of_isNone (by decide +kernel) r)
    · intro _ hr
      exact absurd hr (by decide +kernel)

theorem peerWit_lossRecovery : LossRecoveryOk peerAgreed peerWit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t y h
    peer_at i h
  · unfold RecoveryRoundOk; decide +kernel
  · intro i x m h hr
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i x m h hr
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i j s n x m h hr
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by decide +kernel)
  · intro i t y h
    peer_at i h
  · intro i s n e r hi _ he _ hlen7
    peer_at i hi
    all_goals obtain ⟨rfl, rfl⟩ := hi
    all_goals exact absurd (congrArg Option.isSome he) (by rw [Option.isSome_some]; decide +kernel)

theorem peerWit_localAddress : LocalAddressOk peerWit := by
  intro i j x m hij hx
  peer_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals
    refine ⟨fun y n hy => ?_, fun y n hy => ?_⟩ <;> peer_at i hy <;> obtain ⟨rfl, rfl⟩ := hy <;> rfl

theorem peerWit_returnRoute : ReturnRouteFromOptionOk peerWit := by
  intro x m h hr
  simp only [peerWit, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Entry.received.injEq,
    false_or, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact absurd hr (by decide +kernel)

theorem peerWit_sendAfterClose : SendAfterCloseOk peerWit := by
  unfold SendAfterCloseOk
  peer_rule

theorem peerWit_finAfterClose : FinAfterCloseOk peerAgreed peerWit := by
  unfold FinAfterCloseOk
  peer_rule

theorem peerWit_abortCall : AbortCallOk peerWit := by
  unfold AbortCallOk
  peer_rule

theorem peerWit_abortClose {lcfg : TcpProtoSpec.LocalConfig} : AbortCloseOk peerNet lcfg peerAgreed peerWit := by
  intro i t h
  peer_at i h

theorem peerWit_refused : RefusedOk peerNet peerAgreed peerWit := by
  unfold RefusedOk
  peer_rule

theorem peerWit_closeCall : CloseCallOk peerAgreed peerWit := by
  refine ⟨fun i t h => by peer_at i h, ?_⟩
  intro i t h _ hph
  peer_at i h
  all_goals exact absurd hph (by decide +kernel)

theorem peerWit_lossDetected : LossDetectedOk peerAgreed peerWit := by
  unfold LossDetectedOk
  peer_rule

theorem peerWit_synRequiresOpen : SynRequiresOpenOk peerAgreed peerWit := by
  unfold SynRequiresOpenOk
  peer_rule

theorem peerWit_userTimeout : UserTimeoutOk peerAgreed peerWit := by
  refine ⟨fun i t h => by rcases h with h | h <;> peer_at i h, fun i t h => by peer_at i h⟩

theorem peerWit_reportSound : ReportSoundOk ecfg peerAgreed peerWit := by
  intro i t r h
  peer_at i h
  obtain ⟨rfl, rfl⟩ := h
  exact .inl ⟨18, 52, .finished, by decide +kernel, rfl, Or.inl rfl⟩

/-- The passive side offers no Timestamps (it made no call to), and its
<SYN,ACK> carries none. -/
theorem peerWit_timestampOffer : TimestampOfferOk peerAgreed peerWit false := by
  refine ⟨fun j x m h hsa _ s hs => ?_, fun i x m h _ => ?_⟩
  swap
  · peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals decide +kernel
  peer_at j h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals first
    | exact absurd hsa (by decide +kernel)
    | (have hall : (peerInitialSyn (proj (peerWit.take 2))).all (fun s => s.tsValues.isEmpty) = true := by
         decide +kernel
       rw [hs] at hall
       simp only [Option.all_some] at hall
       rw [hall]
       decide +kernel)

theorem peerWit_challengeThrottle : ChallengeThrottleOk (peerCfgOf 0) ecfg peerAgreed peerWit := by
  intro i x m h
  peer_at i h <;> (obtain ⟨rfl, rfl⟩ := h
                   exact ⟨fun hh => absurd hh (by decide), fun hth => absurd hth (by decide)⟩)

/-- MUST-8: the SYN,ACK's ISS is the clock plus F() (`IsnFormulaOk`). -/
theorem peerWit_isnClockDriven : IsnClockDrivenOk peerNet (peerCfgOf 0) peerAgreed peerWit false := by
  intro _
  unfold IsnFormulaOk
  peer_rule

/-! ## The passive side meets every MUST rule, and is finished -/

/-- **Satisfiable, passive side.** The passive side's endpoint log meets
every MUST rule of the endpoint. -/
theorem peerWit_valid :
    EndpointTrace peerCfgOf 0 peerNet 0 ecfg peerAgreed peerWit :=
  ⟨peerWit_shape, peerWit_times, ecfg_valid, rfl, peerWit_proto_valid, peerWit_rttClear,
   ⟨peerWit_retransmitTiming, peerWit_timerExpiry⟩,
   peerWit_timeoutResend, peerWit_rttSamples, peerWit_rttPerRtt.withCookie false, peerWit_r1,
   peerWit_r2, peerWit_timeoutClose, peerWit_keepAlive, peerWit_congestion, peerWit_caPerRtt,
   peerWit_cwndBound, peerWit_eceTimer, peerWit_ecnResponse, peerWit_cwndReduced,
   peerWit_closeReport, peerWit_urgentReport, peerWit_sendUrgent, peerWit_windowUpdateBacked,
   peerWit_userCallsState, peerWit_open, peerWit_push, ⟨peerWit_icmp, (fun i _ _ h => by peer_at i h), fun i _ _ h => by peer_at i h⟩, peerWit_ipFields,
   peerWit_lossRecovery, peerWit_localAddress, peerWit_returnRoute, peerWit_sendData,
   peerWit_sendAfterClose, peerWit_finAfterClose, peerWit_abortCall, peerWit_receiveData,
   peerWit_abortClose, peerWit_refused, peerWit_closeCall,
   peerWit_lossDetected, peerWit_synRequiresOpen, peerWit_userTimeout, peerWit_reportSound,
   peerWit_timestampOffer,
   peerWit_challengeThrottle, (fun _ _ => peerWit_isnClockDriven), fun i _ close => by peer_at i close⟩

theorem peerWit_noPending : NoPendingEndpointObligations ecfg peerAgreed peerWit := by
  refine ⟨?_, ?_, ?_, fun i t e h => by peer_at i h, ?_, fun i t h => by peer_at i h,
    fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim,
    fun i t y h => by peer_at i h, ?_, fun i t y h => by peer_at i h, ?_,
    fun i t h => by rcases h with h | h <;> peer_at i h, fun i t h => by peer_at i h⟩
  · intro i x m h ha
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd ha (by decide +kernel)
  · intro i t c h _
    peer_at i h
    obtain ⟨rfl, rfl⟩ := h
    decide
  · intro i x m h _ _ _ _ _ uOff hu
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hu (ne_some_of_isNone (by decide +kernel) uOff)
  · intro i t h _ hph
    peer_at i h
    all_goals exact absurd hph (by decide +kernel)
  · intro i x m h hrep
    peer_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hrep (by decide +kernel)
  · intro i j s n x m hij hs hx _ _ _ _ _
    peer_at i hs <;> peer_at j hx
    all_goals obtain ⟨rfl, rfl⟩ := hs
    all_goals obtain ⟨rfl, rfl⟩ := hx
    all_goals
      first
      | exact ⟨4, by decide, by decide, _, _, rfl⟩
      | exact ⟨10, by decide, by decide, _, _, rfl⟩
      | exact ⟨17, by decide, by decide, _, _, rfl⟩

/-- **Satisfiable, passive side, finished.** The connection is complete with
nothing left to do: its protocol log is finished (the deletion in LAST-ACK
made), and the application's CLOSE was carried out by the FIN. -/
theorem peerWit_finished :
    EndpointFinished peerCfgOf 0 peerNet 0 ecfg peerAgreed peerWit :=
  ⟨peerWit_valid, peerWit_proto_finished, peerWit_noPending,
   fun _ => .inl (by decide +kernel),
   fun h => absurd h (by decide), fun i t y h => by peer_at i h,
   fun _ _ expired => (noProbeExpired_absurd (by decide +kernel) expired).elim, fun i t l r h _ _ => by peer_at i h⟩

/-- The log does real work at the application interface: RECEIVE returned
the active side's "hello", SEND gave "world!" and the segment carrying those
six octets went out, the FIN followed it at 5007, and the connection was
deleted in LAST-ACK. -/
theorem peerWit_does_work :
    receivedStream peerWit = hello5 ∧ sendStream peerWit = world6 ∧ worldSent.seg.data = world6 ∧
    rcvdData peerAgreed (proj peerWit) = 5 ∧ sentNew peerAgreed peerWit = 6 ∧
    ourFinSeq (proj peerWit) = some 5007 ∧ ended (proj peerWit) = true := by
  decide +kernel

/-- **Do nothing on CLOSE in CLOSE-WAIT.** RFC 9293 §3.10.4, CLOSE-WAIT:
"Queue this request until all preceding SENDs have been segmentized; then
send a FIN segment, enter LAST-ACK state." The passive side that takes the
application's CLOSE after the peer's FIN and then sends nothing has no FIN
and has not ended, so its log is not finished. -/
theorem close_wait_silent_not_finished :
    ¬EndpointFinished peerCfgOf 0 peerNet 0 ecfg peerAgreed (peerWit.take 15) := by
  intro h
  have := h.2.2.2.1 (by decide +kernel)
  revert this
  decide +kernel

end TcpProtoSpec.PeerEndpoint
