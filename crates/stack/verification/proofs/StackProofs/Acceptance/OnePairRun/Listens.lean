import StackProofs.Acceptance.OnePairRun.Segments
import StackProofs.Acceptance.OnePairRun.Rules

/-! # The log of the host that listens

Of the two segments with "a" only the second comes. The program reads "a" and writes "b", which goes out with the ACK of "a". -/

open TcpProtoSpec TcpProtoSpec.Satisfiable TcpProtoSpec.EndpointSatisfiable TcpProtoSpec.HandshakeRun TcpProtoSpec.PeerLog

set_option autoImplicit false

namespace StackAccept.OnePair

/-- The log of the connection that the listener took. -/
def listens : List (Entry Unit) :=
  [.user 0 (.openPassive none),
   .received (came 0 2048 synOctets synOptions 669149200) peerRecvMore,
   .sent (sent 0 2048 synAckOctets synOptions) peerSendMore,
   .received (came 1000 2048 aOctets [] 669149200) peerRecvMore,
   .rtt 1000 1000,
   .congestion 1000 cwnd0,
   .user 1000 (.receive [97]),
   .user 1000 (.send [98] false true),
   .sent (sent 1000 2047 bOctets []) peerSendMore,
   .received (came 1010 2047 ackOctets [] 669149201) peerRecvMore,
   .rtt 1010 10]

theorem listens_isn : UInt32.ofNat ((config 1048348382 0).isnClock (1000 * 0) + (config 1048348382 0).isnOffset peerNet 80 59103) = 1048348382 := by
  simp only [config, exWireOffset_zero]; decide

theorem listens_proto : ValidTrace (config 1048348382) 0 peerNet 0 agreed (proj listens) := by
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide, by decide +kernel,
    fun h => absurd h (by decide +kernel), fun _ => ⟨isnClockOk_exact _, config_keyed _⟩, ackDeadlinesOk_of_acked _ _ (by decide +kernel),
    ackCountOk_of_bounded _ _ (by decide +kernel), ?_⟩
  rw [show withPrefix (proj listens) = [([], .received (came 0 2048 synOctets synOptions 669149200)),
    ((proj listens).take 1, .sent (sent 0 2048 synAckOctets synOptions)),
    ((proj listens).take 2, .received (came 1000 2048 aOctets [] 669149200)), ((proj listens).take 3, .sent (sent 1000 2047 bOctets [])),
    ((proj listens).take 4, .received (came 1010 2047 ackOctets [] 669149201))] from rfl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · event_rules []
  · event_rules [show (sent 0 2048 synAckOctets synOptions).loc.held = fun _ => false from rfl,
      show (sent 0 2048 synAckOctets synOptions).seg.sackValues = [] from rfl, show (sent 0 2048 synAckOctets synOptions).seg.tsValues = [] from rfl,
      show owedReplies agreed ((proj listens).take 1) = [.synAck] by decide +kernel, listens_isn]
  · event_rules []
  · event_rules [show (sent 1000 2047 bOctets []).loc.held = fun _ => false from rfl,
      show (sent 1000 2047 bOctets []).seg.sackValues = [] from rfl, show (sent 1000 2047 bOctets []).seg.tsValues = [] from rfl,
      show owedReplies agreed ((proj listens).take 3) = [] by decide +kernel]
  · event_rules []

theorem listens_timerExpiry : TimerExpiryOk ecfg.rto agreed listens := by unfold TimerExpiryOk; prefix_rule listens

theorem listens_retransmitTiming : RetransmitTimingOk ecfg.rto agreed listens := by
  unfold RetransmitTimingOk
  simp only [listens, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
    List.cons_append]
  and_intros
  all_goals (try trivial)
  all_goals intro _ y again
  all_goals rw [retransmits_none _ _ _ (by decide +kernel) y] at again; cases again

/-- The SYN,ACK and "b" each give a sample of the round trip. -/
theorem listens_rttSamples : RttSamplesOk agreed listens := by
  intro k t r h
  entry_at listens k h <;> obtain ⟨rfl, rfl⟩ := h
  · refine ⟨3, _, peerRecvMore, by decide, rfl, rfl, by decide +kernel,
      .inl ⟨2, _, peerSendMore, by decide, rfl, by decide +kernel, ⟨1048348382, by decide +kernel⟩, rfl, ?_⟩⟩
    intro j before other z m hz
    have before : j < 3 := before
    rw [List.getElem?_take_of_lt before] at hz
    entry_at listens j hz
    simp at before other
  · refine ⟨9, _, peerRecvMore, by decide, rfl, rfl, by decide +kernel,
      .inl ⟨8, _, peerSendMore, by decide, rfl, by decide +kernel, ⟨1048348383, by decide +kernel⟩, rfl, ?_⟩⟩
    intro j before other z m hz
    have before : j < 9 := before
    rw [List.getElem?_take_of_lt before] at hz
    entry_at listens j hz <;> try (simp at before other)
    obtain ⟨rfl, rfl⟩ := hz
    exact fun _ y inX _ => forall_occupies _ (fun y => occupies _ y = false) (by decide +kernel) y inX

theorem listens_rttPerRtt : RttPerRttOk agreed listens := by
  intro i j s n x m before inside hs hx _ _ acked _
  entry_at listens i hs <;> entry_at listens j hx <;> obtain ⟨rfl, rfl⟩ := hs <;> obtain ⟨rfl, rfl⟩ := hx
  all_goals first
    | exact ⟨4, by decide, by decide +kernel, _, _, rfl⟩
    | exact ⟨10, by decide, by decide +kernel, _, _, rfl⟩

theorem listens_r1 : R1Ok ecfg agreed listens := by
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y before hx hz _ inX _ inZ
  entry_at listens i hx <;> entry_at listens j hz
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hz
  exact absurd ⟨y, inX, inZ⟩ (no_occupied _ (fun y => occupies _ y = true) (by decide +kernel))

theorem listens_r2 : R2Ok ecfg agreed listens := by
  refine ⟨?_, ?_, ?_,
    fun _ _ _ sent probe => (by rw [isWindowProbe_of_noWindowProbes (by decide +kernel) sent] at probe; cases probe),
    fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
  · intro j z n hz _ y _ out
    entry_at listens j hz <;> obtain ⟨rfl, rfl⟩ := hz
    all_goals first
      | (rw [not_outstanding_of_none _ (by decide +kernel)] at out; cases out)
      | (rw [not_outstanding_of_eq _ (by decide +kernel)] at out; cases out)
  · intro i t h; entry_at listens i h
  · unfold RetryAckThresholdOk
    simp only [listens, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
      List.cons_append]
    and_intros
    all_goals (try trivial)
    all_goals exact fun form => absurd form (by decide +kernel)

theorem listens_congestion : CongestionRecordsOk (config 1048348382 0) ecfg.rto peerNet agreed listens := by
  refine ⟨?_, fun i t h => by entry_at listens i h, ?_, fun i t n h => by entry_at listens i h⟩
  · unfold CongestionStepOk; prefix_rule listens
  · intro i x m h _ recovers
    entry_at listens i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd recovers (by decide +kernel)

theorem listens_caPerRtt : CaPerRttOk agreed listens := by
  intro i j s n x m before hs hx _ _
  entry_at listens i hs <;> entry_at listens j hx <;> obtain ⟨rfl, rfl⟩ := hs <;> obtain ⟨rfl, rfl⟩ := hx <;> decide +kernel

theorem listens_open : OpenOk peerNet listens := by
  refine ⟨?_, fun i t c e h => by entry_at listens i h⟩
  intro i t c h
  entry_at listens i h <;> obtain ⟨rfl, rfl⟩ := h <;> refine ⟨?_, ?_, ?_⟩
  all_goals solve
    | rintro l (⟨b, r, h⟩ | h) <;> cases h
    | intro b r h; cases h
    | intro l b r h; cases h

theorem listens_lossRecovery : LossRecoveryOk agreed listens := by no_recovery listens

/-- **The log meets every rule of RFC 9293.** -/
theorem listens_ok : EndpointTrace (config 1048348382) 0 peerNet 0 ecfg agreed listens := by
  refine ⟨?shape, ?times, ecfg_valid, rfl, ?proto, ?rttClear, ?retransmitTiming, ?timeoutResend, ?rttSamples, ?rttPerRtt, ?r1, ?r2,
    ?timeoutClose, ?keepAlive, ?congestion, ?caPerRtt, ?cwndBound, ?eceTimer, ?ecnResponse, ?cwndReduced, ?closeReport,
    ?urgentReport, ?sendUrgent, ?windowUpdate, ?callsState, ?open_, ?push, ?icmp, ?ipFields, ?lossRecovery, ?localAddress,
    ?returnRoute, ?sendData, ?sendAfterClose, ?finAfterClose, ?abortCall, ?receiveData, ?abortClose, ?refused, ?closeCall,
    ?lossDetected, ?synRequiresOpen, ?userTimeout, ?reportSound, ?timestampOffer, ?challengeThrottle, ?isn, ?last⟩
  quiet_rules listens 0
  case closeCall => exact ⟨fun i t h => by entry_at listens i h, fun i t h => by entry_at listens i h⟩
  case shape =>
    intro x there
    simp only [listens, List.mem_cons, List.not_mem_nil, or_false] at there
    rcases there with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> trivial
  case proto => exact listens_proto
  case timeoutResend => intro i j t _ h; entry_at listens i h
  case rttPerRtt => exact listens_rttPerRtt.withCookie false
  case retransmitTiming => exact ⟨listens_retransmitTiming, listens_timerExpiry⟩
  case rttSamples => exact listens_rttSamples
  case r1 => exact listens_r1
  case r2 => exact listens_r2
  case congestion => exact listens_congestion
  case caPerRtt => exact listens_caPerRtt
  case cwndReduced =>
    refine ⟨?_, fun i t h => by entry_at listens i h, ?_, fun i t h => by entry_at listens i h⟩
    · intro i t c pc h _ _ _ ect
      entry_at listens i h
      exact absurd ect (by decide +kernel)
    · intro i x m pc h _ ece
      entry_at listens i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd ece (by decide +kernel)
  case windowUpdate =>
    intro i x m h
    entry_at listens i h <;> obtain ⟨rfl, rfl⟩ := h <;> intro _ bare <;> exact absurd bare (by decide +kernel)
  case open_ => exact listens_open
  case lossRecovery => exact listens_lossRecovery
  case returnRoute =>
    intro x m h route
    simp only [listens, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Entry.received.injEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd route (by decide +kernel)
  case userTimeout => exact ⟨fun i t h => by rcases h with h | h <;> entry_at listens i h, fun i t h => by entry_at listens i h⟩
  case timestampOffer =>
    refine ⟨fun j x m h synAck _ s peer => ?_, fun i x m h _ => ?_⟩
    · entry_at listens j h <;> obtain ⟨rfl, rfl⟩ := h
      all_goals first
        | exact absurd synAck (by decide +kernel)
        | (obtain rfl := Option.some.inj ((show _ = some (segOf synOctets synOptions) from rfl).symm.trans peer); decide +kernel)
    · entry_at listens i h <;> obtain ⟨rfl, rfl⟩ := h <;> decide +kernel

end StackAccept.OnePair
