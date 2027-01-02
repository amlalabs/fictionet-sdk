import StackProofs.Acceptance.OnePairRun.Segments
import StackProofs.Acceptance.OnePairRun.Rules

/-! # The log of the host that dials

It writes "a" before its SYN goes out. The segment with "a" is lost, the retransmission timer expires after a second, and the same
segment goes out again. Then "b" comes, is read and acknowledged. -/

open TcpProtoSpec TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow TcpProtoSpec.EndpointSatisfiable

set_option autoImplicit false

namespace StackAccept.OnePair

/-- The log of the dial. -/
def dials : List (Entry Unit) :=
  [.user 0 (.openActive none false none),
   .sourceSelected 0 (.v4 0x0a000001#32),
   .user 0 (.send [97] false true),
   .sent (sent 0 2048 synOctets synOptions) sendMore,
   .received (came 0 2048 synAckOctets synOptions 1048348383 true) recvMore,
   .rtt 0 0,
   .congestion 0 cwnd0,
   .sent (sent 0 2048 aOctets []) sendMore,
   .timerExpired 1000,
   .congestion 1000 { cwnd := 1460, ssthresh := 2920, smss := 1460 },
   .sent (sent 1000 2048 aOctets []) sendMore,
   .received (came 1000 2048 bOctets [] 1048348383) recvMore,
   .user 1000 (.receive [98]),
   .sent (sent 1010 2047 ackOctets []) sendMore]

theorem dials_isn : UInt32.ofNat ((config 669149199 0).isnClock (1000 * 0) + (config 669149199 0).isnOffset exNet 59103 80) = 669149199 := by
  simp only [config, exWireOffset_zero]; decide

theorem dials_proto : ValidTrace (config 669149199) 0 exNet 0 agreed (proj dials) := by
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide, by decide +kernel,
    fun h => absurd h (by decide +kernel), fun _ => ⟨isnClockOk_exact _, config_keyed _⟩, ackDeadlinesOk_of_acked _ _ (by decide +kernel),
    ackCountOk_of_bounded _ _ (by decide +kernel), ?_⟩
  rw [show withPrefix (proj dials) = [([], .sent (sent 0 2048 synOctets synOptions)),
    ((proj dials).take 1, .received (came 0 2048 synAckOctets synOptions 1048348383 true)), ((proj dials).take 2, .sent (sent 0 2048 aOctets [])),
    ((proj dials).take 3, .sent (sent 1000 2048 aOctets [])), ((proj dials).take 4, .received (came 1000 2048 bOctets [] 1048348383)),
    ((proj dials).take 5, .sent (sent 1010 2047 ackOctets []))] from rfl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · event_rules [show (sent 0 2048 synOctets synOptions).loc.held = fun _ => false from rfl,
      show (sent 0 2048 synOctets synOptions).seg.sackValues = [] from rfl, show (sent 0 2048 synOctets synOptions).seg.tsValues = [] from rfl,
      show owedReplies agreed [] = [] from rfl, dials_isn]
  · event_rules []
  · event_rules [show (sent 0 2048 aOctets []).loc.held = fun _ => false from rfl,
      show (sent 0 2048 aOctets []).seg.sackValues = [] from rfl, show (sent 0 2048 aOctets []).seg.tsValues = [] from rfl,
      show owedReplies agreed ((proj dials).take 2) = [.ackData] by decide +kernel]
  · event_rules [show (sent 1000 2048 aOctets []).loc.held = fun _ => false from rfl,
      show (sent 1000 2048 aOctets []).seg.sackValues = [] from rfl, show (sent 1000 2048 aOctets []).seg.tsValues = [] from rfl,
      show owedReplies agreed ((proj dials).take 3) = [] by decide +kernel]
  · event_rules []
  · event_rules [show (sent 1010 2047 ackOctets []).loc.held = fun _ => false from rfl,
      show (sent 1010 2047 ackOctets []).seg.sackValues = [] from rfl, show (sent 1010 2047 ackOctets []).seg.tsValues = [] from rfl,
      show owedReplies agreed ((proj dials).take 5) = [] by decide +kernel]

/-- "a" is sent again after one retransmission timeout, when the timer has expired. -/
theorem dials_retransmitTiming : RetransmitTimingOk ecfg.rto agreed dials := by
  unfold RetransmitTimingOk
  simp only [dials, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
    List.cons_append]
  and_intros
  all_goals (try trivial)
  all_goals intro _ y again
  all_goals try (rw [retransmits_none _ _ _ (by decide +kernel) y] at again; cases again)
  simp only [retransmits, Bool.and_eq_true] at again
  obtain rfl := forall_occupies _ (fun y => y = 669149200) (by decide +kernel) y again.1.2
  refine .inr (.inl ⟨0, 1000, by decide +kernel, by decide +kernel, fun _ => ⟨8, .timerExpired 1000, by decide, rfl, by decide, trivial, ?_⟩⟩)
  intro j low high s m is
  have high : j < 10 := high
  interval_cases j
  cases is

/-- The one timeout comes one RTO after "a" went. -/
theorem dials_timerExpiry : TimerExpiryOk ecfg.rto agreed dials := by
  unfold TimerExpiryOk
  simp only [dials, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
    List.cons_append]
  and_intros
  all_goals (try trivial)
  · intro y t0 r0 first last
    obtain rfl : 669149200 = y := Option.some.inj ((show _ = some (669149200 : UInt32) by decide +kernel).symm.trans first)
    obtain ⟨rfl, rfl⟩ : 0 = t0 ∧ 1000 = r0 :=
      Prod.mk.inj (Option.some.inj ((show _ = some ((0 : Nat), (1000 : Rat)) by decide +kernel).symm.trans last))
    decide +kernel
  · intro y since _ _ first stalled
    obtain rfl : 669149200 = y := Option.some.inj ((show _ = some (669149200 : UInt32) by decide +kernel).symm.trans first)
    obtain rfl : 0 = since := Option.some.inj ((show _ = some (0 : Nat) by decide +kernel).symm.trans stalled)
    decide +kernel

/-- The SYN gives the one sample of the round trip. -/
theorem dials_rttSamples : RttSamplesOk agreed dials := by
  intro k t r h
  entry_at dials k h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨4, _, recvMore, by decide, rfl, rfl, by decide +kernel,
    .inl ⟨3, _, sendMore, by decide, rfl, by decide +kernel, ⟨669149199, by decide +kernel⟩, rfl, ?_⟩⟩
  intro j before other z m hz
  have before : j < 4 := before
  rw [List.getElem?_take_of_lt before] at hz
  entry_at dials j hz
  simp at before other

/-- "a" was sent twice, so its ACK gives none (Karn). -/
theorem dials_rttPerRtt : RttPerRttOk agreed dials := by
  intro i j s n x m before inside hs hx _ once acked _
  entry_at dials i hs <;> entry_at dials j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs; obtain ⟨rfl, rfl⟩ := hx
  all_goals try exact ⟨5, by decide, by decide +kernel, _, _, rfl⟩
  · exact absurd (once 10 (by decide) (by decide) _ _ rfl (by decide +kernel) 669149200 (by decide +kernel) fun l low high => by
      have low : 7 < l := low
      have high : l ≤ 10 := high
      interval_cases l <;> decide +kernel) (by decide +kernel)
  · exact absurd (once 7 (by decide) (by decide) _ _ rfl (by decide +kernel) 669149200 (by decide +kernel) fun l low high => by
      have low : 7 < l := low
      have high : l ≤ 10 := high
      interval_cases l <;> decide +kernel) (by decide +kernel)

/-- "a" is sent again once, fewer times than R1. -/
theorem dials_r1 : R1Ok ecfg agreed dials := by
  refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
    rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
  intro i j x m z n y before hx hz _ inX _ inZ _ far
  entry_at dials i hx <;> entry_at dials j hz <;> obtain ⟨rfl, rfl⟩ := hx <;> obtain ⟨rfl, rfl⟩ := hz
  all_goals first
    | exact absurd ⟨y, inX, inZ⟩ (no_occupied _ (fun y => occupies _ y = true) (by decide +kernel))
    | (have never := forall_occupies _ (fun y => reached agreed (dials.take 10) y 1000 (thresholds ecfg agreed (dials.take 10) y).1 = false)
          (by decide +kernel) y inX
       exact absurd (never.symm.trans far) (by decide))

/-- R2 for "a", when it is sent again and when its timer expires. -/
theorem a_gives_up_after : (thresholds ecfg agreed (dials.take 10) 669149200).2 = some (.both (.elapsed 100000) (.count 4)) ∧
    (thresholds ecfg agreed (dials.take 8) 669149200).2 = some (.both (.elapsed 100000) (.count 4)) := by decide +kernel

theorem dials_r2 : R2Ok ecfg agreed dials := by
  refine ⟨?_, ?_, ?_,
    fun _ _ _ sent probe => (by rw [isWindowProbe_of_noWindowProbes (by decide +kernel) sent] at probe; cases probe),
    fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
  · intro j z n hz _ y inZ out _ r2 is
    entry_at dials j hz <;> obtain ⟨rfl, rfl⟩ := hz
    all_goals try first
      | (rw [not_outstanding_of_none _ (by decide +kernel)] at out; cases out)
      | (rw [not_outstanding_of_eq _ (by decide +kernel)] at out; cases out)
    obtain rfl := forall_occupies _ (fun y => y = 669149200) (by decide +kernel) y inZ
    obtain rfl := Option.some.inj (a_gives_up_after.1.symm.trans is)
    exact .inl (by decide +kernel)
  · intro i t h _ y earliest r2 is late
    entry_at dials i h
    subst h
    obtain rfl : 669149200 = y := Option.some.inj ((show _ = some (669149200 : UInt32) by decide +kernel).symm.trans earliest)
    obtain rfl := Option.some.inj (a_gives_up_after.2.symm.trans is)
    exact absurd late (by decide +kernel)
  · unfold RetryAckThresholdOk
    simp only [dials, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
      List.cons_append]
    and_intros
    all_goals (try trivial)
    all_goals exact fun form => absurd form (by decide +kernel)

/-- The timeout takes the congestion window down to one segment. -/
theorem dials_congestion : CongestionRecordsOk (config 669149199 0) ecfg.rto exNet agreed dials := by
  refine ⟨?_, ?_, ?_, fun i t n h => by entry_at dials i h⟩
  · unfold CongestionStepOk
    simp only [dials, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
      List.cons_append]
    and_intros
    all_goals (try trivial)
    all_goals exact .inl (by decide +kernel)
  · intro i t h _ _ _ j x m after hx _ data
    entry_at dials i h
    entry_at dials j hx <;> obtain ⟨rfl, rfl⟩ := hx
    all_goals first
      | exact absurd (show _ = _ by decide +kernel) data
      | exact ⟨9, 1000, _, by decide, by decide, rfl, by decide, by decide +kernel⟩
  · intro i x m h _ recovers
    entry_at dials i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd recovers (by decide +kernel)

theorem dials_caPerRtt : CaPerRttOk agreed dials := by
  intro i j s n x m before hs hx _ _
  entry_at dials i hs <;> entry_at dials j hx <;> obtain ⟨rfl, rfl⟩ := hs <;> obtain ⟨rfl, rfl⟩ := hx <;> decide +kernel

theorem dials_open : OpenOk exNet dials := by
  refine ⟨?_, fun i t c e h => by entry_at dials i h⟩
  intro i t c h
  entry_at dials i h <;> obtain ⟨rfl, rfl⟩ := h <;> refine ⟨?_, ?_, ?_⟩
  all_goals try solve
    | rintro l (⟨b, r, h⟩ | h) <;> cases h
    | intro b r h; cases h
    | intro l b r h; cases h
  · intro b r h _ _ j x m after hx syn _
    cases h
    entry_at dials j hx <;> obtain ⟨rfl, rfl⟩ := hx
    all_goals first
      | exact absurd syn (by decide +kernel)
      | exact ⟨1, 0, _, by decide, by decide, rfl, fun n hn => by cases hn; rfl⟩
  · intro l b r h
    cases h
    exact ⟨rfl, by decide +kernel⟩

theorem dials_lossRecovery : LossRecoveryOk agreed dials := by no_recovery dials

/-- **The log meets every rule of RFC 9293.** -/
theorem dials_ok : EndpointTrace (config 669149199) 0 exNet 0 ecfg agreed dials := by
  refine ⟨?shape, ?times, ecfg_valid, rfl, ?proto, ?rttClear, ?retransmitTiming, ?timeoutResend, ?rttSamples, ?rttPerRtt, ?r1, ?r2,
    ?timeoutClose, ?keepAlive, ?congestion, ?caPerRtt, ?cwndBound, ?eceTimer, ?ecnResponse, ?cwndReduced, ?closeReport,
    ?urgentReport, ?sendUrgent, ?windowUpdate, ?callsState, ?open_, ?push, ?icmp, ?ipFields, ?lossRecovery, ?localAddress,
    ?returnRoute, ?sendData, ?sendAfterClose, ?finAfterClose, ?abortCall, ?receiveData, ?abortClose, ?refused, ?closeCall,
    ?lossDetected, ?synRequiresOpen, ?userTimeout, ?reportSound, ?timestampOffer, ?challengeThrottle, ?isn, ?last⟩
  quiet_rules dials 0
  case closeCall => exact ⟨fun i t h => by entry_at dials i h, fun i t h => by entry_at dials i h⟩
  case shape =>
    intro x there
    simp only [dials, List.mem_cons, List.not_mem_nil, or_false] at there
    rcases there with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> trivial
  case proto => exact dials_proto
  case timeoutResend =>
    intro i j t _ h _ _ x m _ sack
    entry_at dials i h
    exact absurd sack (by decide +kernel)
  case rttPerRtt => exact dials_rttPerRtt.withCookie false
  case retransmitTiming => exact ⟨dials_retransmitTiming, dials_timerExpiry⟩
  case rttSamples => exact dials_rttSamples
  case r1 => exact dials_r1
  case r2 => exact dials_r2
  case congestion => exact dials_congestion
  case caPerRtt => exact dials_caPerRtt
  case cwndReduced =>
    refine ⟨?_, ?_, ?_, fun i t h => by entry_at dials i h⟩
    · intro i t c pc h _ _ _ ect
      entry_at dials i h <;> exact absurd ect (by decide +kernel)
    · intro i t h _ ect
      entry_at dials i h; exact absurd ect (by decide +kernel)
    · intro i x m pc h _ ece
      entry_at dials i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd ece (by decide +kernel)
  case windowUpdate =>
    intro i x m h
    entry_at dials i h <;> obtain ⟨rfl, rfl⟩ := h <;> intro _ bare update none_
    all_goals first
      | exact absurd bare (by decide +kernel)
      | exact absurd update (by decide +kernel)
  case open_ => exact dials_open
  case lossRecovery => exact dials_lossRecovery
  case returnRoute =>
    intro x m h route
    simp only [dials, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Entry.received.injEq, false_or] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd route (by decide +kernel)
  case userTimeout =>
    refine ⟨fun i t h over => ?_, fun i t h => by entry_at dials i h⟩
    rcases h with h | h <;> entry_at dials i h
    subst h
    exact absurd over (by decide +kernel)
  case timestampOffer =>
    refine ⟨fun j x m h synAck => ?_, fun i x m h _ => ?_⟩
    · entry_at dials j h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd synAck (by decide +kernel)
    · entry_at dials i h <;> obtain ⟨rfl, rfl⟩ := h <;> decide +kernel

end StackAccept.OnePair
