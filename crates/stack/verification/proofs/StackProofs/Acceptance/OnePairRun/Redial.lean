import StackProofs.Acceptance.OnePairRun.Dials

/-! # A dial given up, and the next one between the same ends

The host of `dials` gives its dial up after 5 ms, with no answer, and dials the same pair 10 s later. The second SYN has the number
of its own time. Each log meets every rule of RFC 9293. -/

open TcpProtoSpec TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow TcpProtoSpec.EndpointSatisfiable

set_option autoImplicit false

namespace StackAccept.OnePair

/-- `synOctets` with a number 2,500,000 higher: 10 s of a clock that counts every 4 microseconds. -/
def againOctets : Bytes :=
  [230, 223, 0, 80, 40, 8, 141, 175, 0, 0, 0, 0, 128, 2, 8, 0, 186, 45, 0, 0, 2, 4, 5, 180, 3, 3, 0, 4, 2, 0, 0, 0]

theorem again_decoded : decode exNet againOctets = .ok (segOf againOctets synOptions) := by decide +kernel

def givenUp : List (Entry Unit) :=
  [.user 0 (.openActive none false none), .sourceSelected 0 (.v4 0x0a000001#32), .sent (sent 0 2048 synOctets synOptions) sendMore,
   .user 5 .close, .wire (.closed 5 .userClose)]

def again : List (Entry Unit) :=
  [.user 10000 (.openActive none false none), .sourceSelected 10000 (.v4 0x0a000001#32),
   .sent (sent 10000 2048 againOctets synOptions) sendMore]

set_option hygiene false in
/-- The rules of `EndpointTrace` that are left for a log with one segment, the SYN of its dial. -/
macro "dial_rules" log:ident chosen:num : tactic => `(tactic| (
  quiet_rules $log:ident $chosen
  case shape =>
    intro x there
    simp only [$log:ident, List.mem_cons, List.not_mem_nil, or_false] at there
    repeat' (rcases there with rfl | there)
    all_goals first | trivial | (subst there; trivial)
  case lossRecovery => no_recovery $log:ident
  case caPerRtt => intro i j s n x m _ _ hx; entry_at $log:ident j hx
  case retransmitTiming =>
    refine ⟨?_, by unfold TimerExpiryOk; prefix_rule $log:ident⟩
    unfold RetransmitTimingOkFor
    simp only [$log:ident, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
      List.cons_append]
    and_intros
    all_goals (try trivial)
    intro _ y once
    rw [retransmits_none _ _ _ (by decide +kernel) y] at once; cases once
  case timeoutResend => intro i j t _ h; entry_at $log:ident i h
  case rttSamples => intro k t r h; entry_at $log:ident k h
  case rttPerRtt =>
    have none_came : RttPerRttOk agreed $log:ident := by intro i j s n x m _ _ _ hx; entry_at $log:ident j hx
    exact none_came.withCookie false
  case r1 =>
    refine ⟨?_, fun _ _ _ _ _ _ _ first _ probe => by
      rw [isWindowProbe_of_noWindowProbes (by decide +kernel) first] at probe; cases probe⟩
    intro i j x m z n y before hx hz
    entry_at $log:ident i hx <;> entry_at $log:ident j hz <;> cases before
  case r2 =>
    refine ⟨?_, ?_, ?_,
      fun _ _ _ sent probe => (by rw [isWindowProbe_of_noWindowProbes (by decide +kernel) sent] at probe; cases probe),
      fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim⟩
    · intro j z n hz _ y inZ out
      entry_at $log:ident j hz
      obtain ⟨rfl, rfl⟩ := hz
      rw [not_outstanding_of_none _ (by decide +kernel)] at out; cases out
    · intro i t h; entry_at $log:ident i h
    · unfold RetryAckThresholdOk
      simp only [$log:ident, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
        List.cons_append]
      and_intros
      all_goals (try trivial)
      exact fun form => absurd form (by decide +kernel)
  case congestion =>
    exact ⟨by unfold CongestionStepOk; prefix_rule $log:ident, fun i t h => by entry_at $log:ident i h,
      fun i x m h => by entry_at $log:ident i h, fun i t n h => by entry_at $log:ident i h⟩
  case cwndReduced =>
    exact ⟨fun i t c pc h => by entry_at $log:ident i h, fun i t h => by entry_at $log:ident i h,
      fun i x m pc h => by entry_at $log:ident i h, fun i t h => by entry_at $log:ident i h⟩
  case windowUpdate =>
    intro i x m h
    entry_at $log:ident i h
    obtain ⟨rfl, rfl⟩ := h
    exact fun bare => absurd bare (by decide +kernel)
  case returnRoute => intro x m h; simp [$log:ident] at h
  case userTimeout =>
    exact ⟨fun i t h => by rcases h with h | h <;> entry_at $log:ident i h, fun i t h => by entry_at $log:ident i h⟩
  case timestampOffer =>
    refine ⟨fun j x m h synAck => ?_, fun i x m h _ => by entry_at $log:ident i h⟩
    entry_at $log:ident j h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd synAck (by decide +kernel)))

theorem givenUp_proto : ValidTrace (config 669149199) 0 exNet 0 agreed (proj givenUp) := by
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide, by decide +kernel,
    fun h => absurd h (by decide +kernel), fun _ => ⟨isnClockOk_exact _, config_keyed _⟩, ackDeadlinesOk_of_acked _ _ (by decide +kernel),
    ackCountOk_of_bounded _ _ (by decide +kernel), ?_⟩
  rw [show withPrefix (proj givenUp) = [([], .sent (sent 0 2048 synOctets synOptions)),
    ((proj givenUp).take 1, .closeRequested 5), ((proj givenUp).take 2, .closed 5 .userClose)] from rfl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_⟩
  · event_rules [show (sent 0 2048 synOctets synOptions).loc.held = fun _ => false from rfl,
      show (sent 0 2048 synOctets synOptions).seg.sackValues = [] from rfl, show (sent 0 2048 synOctets synOptions).seg.tsValues = [] from rfl,
      show owedReplies agreed [] = [] from rfl, dials_isn]
  · event_rules []
  · event_rules []

theorem again_proto : ValidTrace (config 669149199) 0 exNet 0 agreed (proj again) := by
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide, by decide +kernel,
    fun h => absurd h (by decide +kernel), fun _ => ⟨isnClockOk_exact _, config_keyed _⟩, ackDeadlinesOk_of_acked _ _ (by decide +kernel),
    ackCountOk_of_bounded _ _ (by decide +kernel), ?_⟩
  rw [show withPrefix (proj again) = [([], .sent (sent 10000 2048 againOctets synOptions))] from rfl]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  event_rules [show (sent 10000 2048 againOctets synOptions).loc.held = fun _ => false from rfl,
    show (sent 10000 2048 againOctets synOptions).seg.sackValues = [] from rfl,
    show (sent 10000 2048 againOctets synOptions).seg.tsValues = [] from rfl, show owedReplies agreed [] = [] from rfl]

theorem givenUp_open : OpenOk exNet givenUp := by
  refine ⟨fun i t c h => ?_, fun i t c e h => by entry_at givenUp i h⟩
  entry_at givenUp i h <;> obtain ⟨rfl, rfl⟩ := h <;> refine ⟨?_, ?_, ?_⟩
  all_goals try solve
    | rintro l (⟨b, r, h⟩ | h) <;> cases h
    | intro b r h; cases h
    | intro l b r h; cases h
  · intro b r h _ _ j x m after hx syn _
    cases h
    entry_at givenUp j hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨1, 0, _, by decide, by decide, rfl, fun n hn => by cases hn; rfl⟩
  · intro l b r h
    cases h
    exact ⟨rfl, by decide +kernel⟩

theorem again_open : OpenOk exNet again := by
  refine ⟨fun i t c h => ?_, fun i t c e h => by entry_at again i h⟩
  entry_at again i h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals try solve
    | rintro l (⟨b, r, h⟩ | h) <;> cases h
    | intro b r h; cases h
    | intro l b r h; cases h
  · intro b r h _ _ j x m after hx syn _
    cases h
    entry_at again j hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨1, 10000, _, by decide, by decide, rfl, fun n hn => by cases hn; rfl⟩
  · intro l b r h
    cases h
    exact ⟨rfl, by decide +kernel⟩

/-- **Both logs meet every rule of RFC 9293.** -/
theorem givenUp_ok : EndpointTrace (config 669149199) 0 exNet 0 ecfg agreed givenUp := by
  refine ⟨?shape, ?times, ecfg_valid, rfl, ?proto, ?rttClear, ?retransmitTiming, ?timeoutResend, ?rttSamples, ?rttPerRtt, ?r1, ?r2,
    ?timeoutClose, ?keepAlive, ?congestion, ?caPerRtt, ?cwndBound, ?eceTimer, ?ecnResponse, ?cwndReduced, ?closeReport,
    ?urgentReport, ?sendUrgent, ?windowUpdate, ?callsState, ?open_, ?push, ?icmp, ?ipFields, ?lossRecovery, ?localAddress,
    ?returnRoute, ?sendData, ?sendAfterClose, ?finAfterClose, ?abortCall, ?receiveData, ?abortClose, ?refused, ?closeCall,
    ?lossDetected, ?synRequiresOpen, ?userTimeout, ?reportSound, ?timestampOffer, ?challengeThrottle, ?isn, ?last⟩
  dial_rules givenUp 0
  case proto => exact givenUp_proto
  case open_ => exact givenUp_open
  case closeCall =>
    refine ⟨fun i t h => ?_, fun i t h _ _ => ?_⟩ <;> entry_at givenUp i h
    · exact ⟨3, 5, rfl, rfl, by decide +kernel⟩
    · exact ⟨fun _ => ⟨4, 5, by decide +kernel, rfl⟩, fun waits => absurd waits (by decide +kernel)⟩

theorem again_ok : EndpointTrace (config 669149199) 0 exNet 0 ecfg agreed again := by
  refine ⟨?shape, ?times, ecfg_valid, rfl, ?proto, ?rttClear, ?retransmitTiming, ?timeoutResend, ?rttSamples, ?rttPerRtt, ?r1, ?r2,
    ?timeoutClose, ?keepAlive, ?congestion, ?caPerRtt, ?cwndBound, ?eceTimer, ?ecnResponse, ?cwndReduced, ?closeReport,
    ?urgentReport, ?sendUrgent, ?windowUpdate, ?callsState, ?open_, ?push, ?icmp, ?ipFields, ?lossRecovery, ?localAddress,
    ?returnRoute, ?sendData, ?sendAfterClose, ?finAfterClose, ?abortCall, ?receiveData, ?abortClose, ?refused, ?closeCall,
    ?lossDetected, ?synRequiresOpen, ?userTimeout, ?reportSound, ?timestampOffer, ?challengeThrottle, ?isn, ?last⟩
  dial_rules again 10000000
  case proto => exact again_proto
  case open_ => exact again_open
  case closeCall => exact ⟨fun i t h => by entry_at again i h, fun i t h => by entry_at again i h⟩

end StackAccept.OnePair

#print axioms StackAccept.OnePair.givenUp_ok
#print axioms StackAccept.OnePair.again_ok
