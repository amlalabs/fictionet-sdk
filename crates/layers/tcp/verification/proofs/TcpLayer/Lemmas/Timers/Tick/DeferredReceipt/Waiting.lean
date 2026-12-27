import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Deadlines
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # TcpLayerTopTimersTickDeferredReceipt: the waiting row fields and the backoff log they keep -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

section UnifiedBranches
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Helper: `arm_idle` preserves the idle timer bounds on `backoff_waiting_first` when
`idle = .On` and `una = max`. -/
theorem waiting_backoff_idle_bounds
    {row after : conn.Conn Bf Rn} {now : U64}
    (hft : HasFourTuple row.state) (huna : row.send.una = row.send.max)
    (hkaMs : row.keep_alive_ms = seq.FAR ∨ (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hutMs : row.user_timeout_ms = seq.FAR ∨ (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hkaOff : after.keep_alive_ms = seq.FAR → after.keep_alive_owed = .No)
    (hstate : after.state = row.state) (hsend : after.send = row.send)
    (hidleEq : after.idle = row.idle)
    (hkaMsEq : after.keep_alive_ms = row.keep_alive_ms)
    (hutMsEq : after.user_timeout_ms = row.user_timeout_ms)
    (hnow : after.now = now) (hkaFromLe : after.keep_alive_from.val ≤ now.val)
    (hrtoLo : 1000 ≤ after.rtt.rto.val)
    (hon : row.idle = .On)
    (hkaVal : after.keep_alive_at.val = keepAliveDeadline after)
    (hutVal : after.user_timeout_at.val = userTimeoutDeadline after)
    (hidleVal : after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val) :
    (after.user_timeout_at ≠ seq.FAR → after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
      (TcpEffect.undelivered after = true ∨
        (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val))) ∧
    (after.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive after ∧
      ∃ t_arm, t_arm ≤ after.now.val ∧ t_arm < after.timers.idle.val) ∧
    after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val ∧
    (after.keep_alive_ms = seq.FAR → after.keep_alive_owed = .No) ∧
    (after.idle = .Off → after.keep_alive_at = seq.FAR ∧ after.user_timeout_at = seq.FAR ∧
      after.keep_alive_owed = .No) ∧
    (after.idle = .On → after.keep_alive_at.val = keepAliveDeadline after ∧
      after.user_timeout_at.val = userTimeoutDeadline after) := by
  have hunaAfter : after.send.una = after.send.max := by rw [hsend]; exact huna
  have hftAfter : HasFourTuple after.state := hstate.symm ▸ hft
  have hite_lt : ∀ {P : Prop} [Decidable P] {a : Nat},
      (if P then seq.FAR.val else a) < seq.FAR.val → ¬ P ∧ a < seq.FAR.val := by
    intro P _ a h
    by_cases hp : P
    · rw [ite_eq_left hp] at h; exact (Nat.lt_irrefl _ h).elim
    · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩
  have hite_lt_else : ∀ {P : Prop} [Decidable P] {a : Nat},
      (if P then a else seq.FAR.val) < seq.FAR.val → P ∧ a < seq.FAR.val := by
    intro P _ a h
    by_cases hp : P
    · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
    · rw [ite_eq_right hp] at h; exact (Nat.lt_irrefl _ h).elim
  have hutValid : after.user_timeout_at ≠ seq.FAR →
      after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
      ¬ (after.send.window = 0#u64 ∧ after.probe_answered = .Yes ∧ after.send.una ≠ after.send.iss) ∧
      (TcpEffect.undelivered after = true ∨
        (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val)) := by
    intro hne
    have hlt := (u64_lt_far_iff _).mpr hne
    rw [hutVal] at hlt
    unfold userTimeoutDeadline at hlt
    dsimp only at hlt
    obtain ⟨h1, hlt⟩ := hite_lt hlt
    obtain ⟨h2, hlt⟩ := hite_lt hlt
    refine ⟨fun he => h1 (Or.inl he), hftAfter, ?_, ?_⟩
    · rintro ⟨hw0, hpa, hns⟩
      exact h2 ⟨hw0, by rw [hpa], by simpa [beq_iff_eq] using hns⟩
    · by_cases hund : TcpEffect.undelivered after = true
      · exact Or.inl hund
      · rw [ite_eq_right hund] at hlt
        obtain ⟨h3, _⟩ := hite_lt_else hlt
        exact Or.inr h3
  have hkaValid : after.keep_alive_at ≠ seq.FAR →
      after.keep_alive_ms ≠ seq.FAR ∧ after.keep_alive_owed = .No ∧
      (after.state = .Established ∨ after.state = .CloseWait ∨ after.state = .FinWait2) := by
    intro hne
    have hlt := (u64_lt_far_iff _).mpr hne
    rw [hkaVal] at hlt
    unfold keepAliveDeadline at hlt
    dsimp only at hlt
    obtain ⟨h1, _⟩ := hite_lt hlt
    refine ⟨fun h => h1 (Or.inl h), ?_, ?_⟩
    · cases ho : after.keep_alive_owed
      · rfl
      · exact (h1 (Or.inr (Or.inr (Or.inr (by rw [ho]))))).elim
    · cases hs : after.state
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact Or.inl rfl
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
      · exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
  refine ⟨fun hne => by
      obtain ⟨h1, h2, _, h4⟩ := hutValid hne
      exact ⟨h1, h2, h4⟩,
    fun hne => ?_, hidleVal, hkaOff,
    (fun hoff => by rw [hidleEq, hon] at hoff; cases hoff),
    fun _ => ⟨hkaVal, hutVal⟩⟩
  have hidleLt := (u64_lt_far_iff _).mpr hne
  rw [hidleVal] at hidleLt
  have hkaPos : after.keep_alive_at ≠ seq.FAR → after.keep_alive_from.val < after.keep_alive_at.val := by
    intro hkaNe
    have hkaLt := (u64_lt_far_iff _).mpr hkaNe
    rw [hkaVal] at hkaLt ⊢
    exact (TcpLayerTopTimersRowEmitResidual.keepAliveDeadline_lt_far after hkaLt
      (fun on => by rw [hkaMsEq] at on ⊢; exact (hkaMs.resolve_left on).1)
      (fun _ => .inr (Nat.le_trans (by decide) hrtoLo))).2.2.2.2
  have hutPos : after.user_timeout_at ≠ seq.FAR →
      min after.last_heard.val (min after.retrans.retry_since.val after.retrans.probe_since.val) < after.user_timeout_at.val := by
    intro hutNe
    have since := TcpEffect.le_undeliveredSince after
    change min after.retrans.retry_since.val after.retrans.probe_since.val ≤ _ at since
    obtain ⟨hutMsNe, _, _, _⟩ := hutValid hutNe
    have hutLt := (u64_lt_far_iff _).mpr hutNe
    have hutGe1 : 1 ≤ after.user_timeout_ms.val := by
      rw [hutMsEq] at hutMsNe ⊢
      rcases hutMs with h | h
      · exact (hutMsNe h).elim
      · exact h.1
    rw [hutVal] at hutLt ⊢
    unfold userTimeoutDeadline at hutLt ⊢
    dsimp only at hutLt ⊢
    obtain ⟨h1, hutLt⟩ := hite_lt hutLt
    obtain ⟨h2, hutLt⟩ := hite_lt hutLt
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hund : TcpEffect.undelivered after = true
    · rw [ite_eq_left hund] at hutLt ⊢
      by_cases hhop : TcpEffect.halfOpenPassive after = true
      · rw [ite_eq_left hhop] at hutLt ⊢
        obtain ⟨h0, hutLt⟩ := hite_lt hutLt
        rw [ite_eq_right h0]
        by_cases hrl : TcpEffect.resendLeft after = true
        · rw [ite_eq_left hrl] at hutLt ⊢
          exact lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
        · rw [ite_eq_right hrl] at hutLt ⊢
          replace hutLt := (max_lt_iff.mp hutLt).1
          exact lt_of_le_of_lt (Nat.min_le_right _ _) (lt_max_of_lt_left (by omega))
      · rw [ite_eq_right hhop] at hutLt ⊢
        exact lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    · rw [ite_eq_right hund] at hutLt ⊢
      obtain ⟨h3, hutLt⟩ := hite_lt_else hutLt
      rw [ite_eq_left h3]
      replace hutLt := (max_lt_iff.mp hutLt).1
      exact lt_of_le_of_lt (Nat.min_le_left _ _) (lt_max_of_lt_left (by omega))
  constructor
  · refine ⟨by rw [hidleEq]; exact hon, ?_⟩
    by_cases hkaNe : after.keep_alive_at ≠ seq.FAR
    · obtain ⟨h1, h2, h3⟩ := hkaValid hkaNe
      exact Or.inl ⟨hkaNe, h1, h2, h3, hunaAfter.symm⟩
    · have hkaEq : after.keep_alive_at = seq.FAR := Classical.not_not.mp hkaNe
      have hutNe : after.user_timeout_at ≠ seq.FAR := fun h => by
        rw [hkaEq, h] at hidleLt; simp at hidleLt
      obtain ⟨h1, h2, h3, h4⟩ := hutValid hutNe
      exact Or.inr ⟨hutNe, h1, h2, h3, h4⟩
  · refine ⟨min after.keep_alive_from.val (min after.last_heard.val (min after.retrans.retry_since.val after.retrans.probe_since.val)),
      by rw [hnow]; exact le_trans (Nat.min_le_left _ _) hkaFromLe, ?_⟩
    rw [hidleVal]
    refine lt_min ?_ ?_
    · by_cases hkaNe : after.keep_alive_at ≠ seq.FAR
      · exact lt_of_le_of_lt (Nat.min_le_left _ _) (hkaPos hkaNe)
      · have hkaEq : after.keep_alive_at = seq.FAR := Classical.not_not.mp hkaNe
        have hutNe : after.user_timeout_at ≠ seq.FAR := fun h => by
          rw [hkaEq, h] at hidleLt; simp at hidleLt
        have := hutPos hutNe
        have := (u64_lt_far_iff _).mpr hutNe
        rw [hkaEq]; omega
    · by_cases hutNe : after.user_timeout_at ≠ seq.FAR
      · exact lt_of_le_of_lt (Nat.min_le_right _ _) (hutPos hutNe)
      · have hutEq : after.user_timeout_at = seq.FAR := Classical.not_not.mp hutNe
        have hkaNe : after.keep_alive_at ≠ seq.FAR := fun h => by
          rw [h, hutEq] at hidleLt; simp at hidleLt
        have := hkaPos hkaNe
        have := (u64_lt_far_iff _).mpr hkaNe
        rw [hutEq]; omega

/-- Named field equalities between `row1`, `row`, `rowI`, and `marked` in `deferred_backoff_branch`. -/
structure WaitingRowFields (row rowI row1 marked : conn.Conn Bf Rn)
    (rtt' : fictionet_core.rtt.Tcp) (deadline now : U64) : Prop where
  state : row1.state = row.state
  send : row1.send = row.send
  rtt : row1.rtt = rtt'
  rtt_config : row1.rtt_config = row.rtt_config
  settings : row1.settings = row.settings
  reopen : row1.reopen = row.reopen
  opened : row1.opened = row.opened
  probe_answered : row1.probe_answered = row.probe_answered
  idle : row1.idle = row.idle
  keep_alive_ms : row1.keep_alive_ms = row.keep_alive_ms
  user_timeout_ms : row1.user_timeout_ms = row.user_timeout_ms
  keep_alive_owed : row1.keep_alive_owed = conn.KeepAlive.No ∨
    (row1.keep_alive_owed = conn.KeepAlive.Owed ∧ row1.idle = conn.Idle.On ∧
      keepAliveDeadline ({ row1 with incarnation.keep_alive_owed := conn.KeepAlive.No } :
        conn.Conn Bf Rn) ≤ now.val ∧
      keepAliveDeadline ({ row1 with incarnation.keep_alive_owed := conn.KeepAlive.No } :
        conn.Conn Bf Rn) < seq.FAR.val)
  now : row1.now = now
  generation : row1.generation = row.generation
  ends : row1.ends = row.ends
  bound : row1.bound = row.bound
  listener_port : row1.listener_port = row.listener_port
  reset : row1.reset = row.reset
  /-- A held expiry is a retransmission timeout: `recover` := SND.UNA (RFC 6582 section 3.2
  step 4). -/
  congestion : row1.congestion = { row.congestion with recover := row.send.una }
  cc : row1.cc = row.cc
  agreed : row1.agreed = row.agreed
  send_cold : row1.send_cold = { row.send_cold with
    limited_sent := marked.send_cold.limited_sent,
    limited_credit := marked.send_cold.limited_credit,
    sack_dups := 0#u8 }
  /-- `retransmit_timeout` clears the credit owed with its bit (`clear_limited_transmit`). -/
  marked_credit_zero : (row.send_cold.limited_credit ≠ 0#u8 →
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) →
    marked.send_cold.limited_credit = 0#u8
  recv : row1.recv = row.recv
  recv_cold : row1.recv_cold = row.recv_cold
  send_buffer : row1.send_buffer = row.send_buffer
  recv_buffer : row1.recv_buffer = row.recv_buffer
  early : row1.early = row.early
  sacked : row1.sacked = row.sacked
  karn : row1.karn = row.karn
  resend : row1.resend = row.resend
  ecn : row1.ecn = { row.ecn with
    timer_hold := false
    reduced_until := TcpLayerTier1.waitingFirstReducedUntil row.send (decide (row.send.una = row.send.iss)) }
  probes_unanswered : row1.probes_unanswered = row.probes_unanswered
  last_heard : row1.last_heard = row.last_heard
  retry_since : row1.retrans.retry_since = row.retrans.retry_since
  tw_at_far : row1.tw_at_far = row.tw_at_far
  ack_delay_ms : row1.ack_delay_ms = row.ack_delay_ms
  challenge : row1.challenge = row.challenge
  tx_base_sum : row1.tx_base_sum = row.tx_base_sum
  tx_max_len : row1.tx_max_len = row.tx_max_len
  tos : row1.tos = row.tos
  hop_limit : row1.hop_limit = row.hop_limit
  nagle : row1.nagle = row.nagle
  has_rx_ack_window : row1.has_rx_ack_window = row.has_rx_ack_window
  last_rx_ack_window : row1.last_rx_ack_window = row.last_rx_ack_window
  ts_recent : row1.ts_recent = row.ts_recent
  last_ack_sent : row1.last_ack_sent = row.last_ack_sent
  timers_retransmit : row1.timers.retransmit = deadline
  timers_time_wait : row1.timers.time_wait = row.timers.time_wait
  owes : row1.owes = true
  reports : row1.reports = marked.reports
  retrans : row1.retrans = marked.retrans
  probe_at : row1.retrans.probe_at = row.retrans.probe_at
  cold_mask : row1.cold_mask = TcpEffect.backoffColdMask marked
  /-- `retransmit_timeout` keeps the `COLD_IW` bit (`clear_limited_transmit` clears only
  `COLD_LIMITED`; the mask refresh keeps both). -/
  cold_iw : (row1.cold_mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val)
  keep_alive_from : row1.keep_alive_from = rowI.keep_alive_from
  last_keep_alive : row1.last_keep_alive = row.last_keep_alive
  timers_ack_cases : row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack
  ack_owed_imp : row1.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR
  ack_owed_mono : row.ack_owed = true → row1.ack_owed = true
  timers_persist_cases : row1.timers.persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped row1 ∨ row1.timers.persist = row.timers.persist
  timers_wake_eq : row1.timers.wake.val = min row1.timers.retransmit.val
    (min row1.timers.ack.val (min row1.timers.time_wait.val
      (min row1.timers.persist.val row1.timers.idle.val)))
  isn : row1.isn = row.isn
  first_handoff : row1.retrans.first_handoff = row.retrans.first_handoff
  isn_chosen_at : row1.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at
  next_rtt_config : row1.next_rtt_config = row.next_rtt_config
  orphaned : row1.orphaned = row.orphaned
  ended : row1.incarnation.ended = row.incarnation.ended
  /-- `retransmit_timeout` cancels the path retry (`Flight::cancel_retry`). -/
  flight : row1.flight = TcpEffect.flightCancelled row.flight

theorem WaitingRowFields.ka_owed_rxs_due {laws : TcpStorageLaws mem}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {row rowI row1 marked : conn.Conn Bf Rn}
    {rtt' : fictionet_core.rtt.Tcp} {deadline now : U64}
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row1.state) (owed : row1.keep_alive_owed = .Owed)
    (probes : 0 < row1.probes_unanswered.val)
    (r : Rx) (hr : r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process)) :
    r.t + row1.keep_alive_ms.val ≤ row1.now.val := by
  rcases hwf.keep_alive_owed with clear | ⟨_, on, due, finite⟩
  · rw [clear] at owed
    cases owed
  · obtain ⟨ready, _⟩ := KaOwedDue.at_deadline due finite
    change 0 < row1.incarnation.probes_unanswered.val at probes
    simp only [probes, ↓reduceIte] at ready
    have delay : row1.last_heard.val + row1.keep_alive_ms.val ≤ now.val := ready.1
    have seen := ((hm.alive_sync (hwf.state ▸ four)).2.1 (hwf.idle.symm.trans on)).1 r hr
    rw [← hwf.last_heard] at seen
    rw [hwf.now]
    exact (Nat.add_le_add_right seen _).trans delay

/-- The row parts a waiting row's deferred RTO receipt changes. -/
def waitingChangedParts : List Part :=
  [.keepAliveFrom, .keepAliveOwed, .ecnState, .retransState, .timersRetransmit, .rtt, .ackOwed, .timersAck,
    .congestion]

/-- A waiting row's deferred RTO receipt keeps every other part. -/
theorem waiting_parts_same {row rowI row1 marked : conn.Conn Bf Rn}
    {rtt' : fictionet_core.rtt.Tcp} {deadline now : U64}
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now) (hle : row.now.val ≤ now.val) :
    ∀ part, part ∉ waitingChangedParts → part.Same row row1 := by
  intro part hnot
  cases part <;>
    first
    | exact False.elim (hnot (by decide))
    | { simp only [Part.Same, TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps,
        hwf.state, hwf.send, hwf.rtt_config, hwf.settings, hwf.reopen, hwf.opened,
        hwf.probe_answered, hwf.idle, hwf.keep_alive_ms, hwf.user_timeout_ms,
        hwf.generation, hwf.ends, hwf.bound, hwf.listener_port, hwf.reset, hwf.congestion, hwf.cc, hwf.agreed,
        hwf.send_cold, hwf.recv, hwf.recv_cold, hwf.send_buffer, hwf.recv_buffer,
        hwf.early, hwf.sacked, hwf.karn, hwf.resend, hwf.ecn, hwf.probes_unanswered, hwf.last_heard,
        hwf.retry_since, hwf.tw_at_far, hwf.ack_delay_ms, hwf.challenge,
        hwf.tx_base_sum, hwf.tx_max_len, hwf.tos, hwf.hop_limit, hwf.nagle,
        hwf.has_rx_ack_window, hwf.last_rx_ack_window, hwf.ts_recent, hwf.last_ack_sent,
        hwf.timers_time_wait, hwf.now, hwf.probe_at, hwf.orphaned, hwf.ended, hle, and_self] }

/-- Observations kept by a waiting deferred backoff (identical to `backoffKept` without
`.listenCarried`, so `.SynSent` where `phase = .start` is covered directly and
`syn_recv_listen_carried` is discharged under its own `row1.state = .SynReceived` hypothesis). -/
def waitingBackoffKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns,
    .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .stall,
    .pfx, .pathRoom, .ackAllowance, .settingsRead, .probeLatch, .newest]

theorem waiting_backoff_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    let es := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
    ∀ o ∈ waitingBackoffKept, o.Kept deviceMtu nm l inc (l ++ es.map (closeEv nm inc.pair)) (es.map Ev.entry) := by
  dsimp only
  set es : List (Entry Msg) := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
  have hentries : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hproj : proj (entries inc.log ++ es) = cwOpt cr t inc.proto :=
    proj_backoff (entries inc.log) t cong cr na rep
  have hproto : (Inc.appendOwn inc (es.map Ev.entry)).proto = cwOpt cr t inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [hentries, hproj]
  have hnoOpen : ∀ e ∈ es.map Ev.entry, e.isOpen = false := by
    intro e he
    obtain ⟨entry, member, rfl⟩ := List.mem_map.1 he
    rcases mem_backoff member with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  intro o kept
  cases o <;>
    first
    | exact False.elim ((by decide : _ ∉ waitingBackoffKept) kept)
    | simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, hentries, hproto]
  case newest =>
    intro y h
    cases cr
    · exact h
    · rwa [show cwOpt true t inc.proto = inc.proto ++ [.cwndReduced t] from rfl,
        TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h
  case probeLatch =>
    cases cr
    · rfl
    · show probeLatched inc.agreed (inc.proto ++ [.cwndReduced t]) =
        probeLatched inc.agreed inc.proto
      exact probeLatched_snoc_of _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h)
  case settingsRead =>
    apply settingsReads_append_noSettings
    intro entry member
    rcases mem_backoff member with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  case names =>
    rw [toHostLog_append]
    exact fun _ member => names_subset_append _ _ member
  case awaits =>
    rw [toHostLog_append, toHostLog_closeEvs]
    apply awaitsAt_append_conns
    intro tag member
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 member
    rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  case live =>
    refine ⟨by rw [ended_cw]; exact id, by rw [awaitingRstClose_cw]; exact id,
      pendingAbort_cw _ _ _ _, by rw [abortCall_backoff]; exact id, ?_⟩
    unfold connectionLive
    rw [openCall_backoff, hproj, phase_cw, ended_cw]
    exact id
  case owed => exact owedReplies_cw _ _ _ _
  case obl => exact fun _ => (by exact_flag obligations)
  case bytesSent => exact congrFun (bytesSent_cw _ _ _)
  case phase => exact phase_cw _ _ _ _
  case calls =>
    refine ⟨?_, ?_, closeCall_backoff _ _ _ _ _ _, ?_⟩
    · unfold listening
      rw [lastCall_backoff, hproj, ended_cw, peerSyn_cw, ourSyns_cw]
      rfl
    · rw [appendOwn_log]
      exact TcpLayerTopTimersTickReads.listens_append_noOpen _ _ hnoOpen
    · simp only [es, nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn,
        diffservNow, ttlNow, openedPassively, lastCall_backoff, and_self]
  case released =>
    simp only [TcpLayerLogReleased.releasedIn_eq_lastCall, hentries, es, lastCall_backoff]
  case syns =>
    simp only [ourSyns_cw, peerSyns_cw, peerSyn_cw, passiveOpen_cw, crossingSyns_cw,
      crossingOptionsSettled_cw, established_cw, and_self]
  case stateFlags =>
    simp only [timeWait_cw, closing_cw, lastAck_cw, ourFinAcked_cw, and_self]
  case snd =>
    refine ⟨sndState_cw _ _ _ _, ourFinSeq_cw _ _ _, sentBefore_cw _ _ _ _,
      ackedStreamOffset_cw _ _ _ _, ?_⟩
    unfold cwOpt
    split
    · exact TcpLayerEdge.maxOfferedEdge_not_received (fun _ h => nomatch h)
    · rfl
  case streams =>
    simp only [es, sendStream_backoff, written_backoff, sentNew_backoff, receivedStream_backoff,
      urgentEndOffset_backoff, and_self]
  case rcv =>
    simp only [receiveState_cw, peerFinSeq_cw, rcvUpOffset_cw, rcvdData_cw,
      peerOctets_cw, acceptedBytes_cw, recvOctets_cw, and_self]
  case sentAcks =>
    refine ⟨receiveState_cw _ _ _ _, ?_⟩
    intro n e _ accepted
    simpa only [SentAcksOk, sentAcks_cw] using accepted
  case ts =>
    rw [tsState_cw]
    exact ⟨id, fun state stateEq => ⟨state, stateEq, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp only [rxs_cw, and_self]
  case alive =>
    simp only [keepAlivesUnanswered_cw, lastKeepAliveTime_cw, probesAnswered_cw, and_self]
  case stall =>
    refine ⟨by rw [hproj, sndState_cw]; rfl, ?_⟩
    intro y outstandingY
    obtain ⟨_, stall, _, _⟩ :=
      stall_append tcpEndpointConfig inc.agreed y t es (entries inc.log)
        (fun _ member => stallQuiet_of_backoff member) outstandingY
    exact ⟨stall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y es
        (entries inc.log) (fun _ member => stallQuiet_of_backoff member) outstandingY, fun k same =>
      TcpLayerTopTimersTickRtoRmiLog.sameR1Stall_append_stallQuiet inc.agreed _ es y k
        (fun _ member => stallQuiet_of_backoff member) outstandingY same⟩
  case pfx => exact ⟨es, rfl⟩
  case pathRoom =>
    intro old e member time mtu kind
    rcases mem_cw cr t inc.proto member with previous | reduced
    · exact old e previous time mtu kind
    · subst e
      rcases kind with impossible | impossible <;> cases impossible
  case ackAllowance => exact ackAllowance_cw _ _ _ _

theorem rowPendingReports_r1_mem {B E : Type} (row : conn.Conn B E) (r0 : Report) :
    r0 ∈ rowPendingReports { row with reports := r1Reports row } ↔
      r0 ∈ rowPendingReports row ∨
        ((!row.retrans.r1_advised &&
          (match row.settings.reports with | .On => true | .Off => false)) = true ∧
          r0 = .excessiveRetransmission) := by
  unfold rowPendingReports r1Reports
  cases row.retrans.r1_advised <;> cases row.settings.reports <;>
    cases row.reports.r1 <;> cases row.reports.close <;>
    simp <;> tauto

/-- The marker after `backoff_waiting_first` (crates/layers/tcp/src/output.rs:1810,
`TcpLayerTier1.waitingFirstReducedUntil`) covers the data end and ISS + 1
(`MarkerCovers`, RFC 3168 section 6.1.2): a timeout before any data counts as
this window's reduction, so with SND.UNA = ISS and SND.MAX = ISS (the first
SYN or SYN,ACK deferred) the marker is ISS + 1, the window the SYN opens, and
otherwise it is SND.MAX, past ISS (`TcpLayerTier1.eceDataEnd_le_max`). -/
theorem waitingBackoff_marker_covers {B E : Type} (row : conn.Conn B E)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una.val ≤ row.send.max.val)
    (hlim : row.send.max.val < seq.LIMIT.val) :
    max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) ≤
      (TcpLayerTier1.waitingFirstReducedUntil row.send
        (decide (row.send.una = row.send.iss))).val := by
  have hde := TcpLayerTier1.eceDataEnd_le_max row.send
  have hL : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  unfold TcpLayerTier1.waitingFirstReducedUntil
  split
  · rename_i hs
    have hu : row.send.una = row.send.iss := of_decide_eq_true hs
    have huv : row.send.una.val = row.send.iss.val := by rw [hu]
    split
    · rename_i hmi
      have hmv : row.send.max.val = row.send.iss.val := by rw [hmi]
      rw [core.num.U64.saturating_add_val_eq]
      have hmx : UScalar.max .U64 = 2 ^ 64 - 1 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      have h1 : (1#u64).val = 1 := rfl
      rw [hmx, h1]
      exact Nat.max_le.mpr ⟨by omega, by omega⟩
    · rename_i hmi
      have hne : row.send.max.val ≠ row.send.iss.val := fun h => hmi (UScalar.eq_of_val_eq h)
      exact Nat.max_le.mpr ⟨hde, by omega⟩
  · rename_i hs
    have hne : row.send.una.val ≠ row.send.iss.val := fun h => hs (decide_eq_true (UScalar.eq_of_val_eq h))
    exact Nat.max_le.mpr ⟨hde, by omega⟩

end UnifiedBranches

end TcpLayerTopTimersTickDeferredReceipt
