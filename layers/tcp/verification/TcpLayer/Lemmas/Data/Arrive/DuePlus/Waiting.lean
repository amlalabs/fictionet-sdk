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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.DuePlus.Helpers
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Rto.Idle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Rfc
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Waiting
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopDataArriveDuePlus: WaitingRowFields, the idle bounds and RowMatchesInc of a waiting deferred backoff -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueKeep
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

section OpenDueTickPlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ### Unified deferred waiting RTO backoff preserving `TcpTopInvPlus` (`unheld` & `heldExpiry` below R2) -/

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
  reset : row1.reset = row.reset
  /-- A held expiry is a retransmission timeout: `recover` := SND.UNA (RFC 6582 section 3.2
  step 4). -/
  congestion : row1.congestion = { row.congestion with recover := row.send.una }
  cc : row1.cc = row.cc
  agreed : row1.agreed = row.agreed
  send_cold : row1.send_cold = { row.send_cold with
    limited_sent := marked.send_cold.limited_sent,
    limited_credit := marked.send_cold.limited_credit }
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
  outstanding_since : row1.outstanding_since = row.outstanding_since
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
  cold_mask : row1.cold_mask = marked.cold_mask
  /-- `retransmit_timeout` keeps the `COLD_IW` bit (`clear_limited_transmit` clears only
  `COLD_LIMITED`; the mask refresh keeps both). -/
  cold_iw : (row1.cold_mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val)
  keep_alive_from : row1.keep_alive_from = rowI.keep_alive_from
  last_keep_alive : row1.last_keep_alive = row.last_keep_alive
  timers_ack_cases : row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack
  ack_owed_imp : row1.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR
  ack_owed_mono : row.ack_owed = true → row1.ack_owed = true
  timers_persist_cases : row1.timers.persist = seq.FAR ∨ row1.timers.persist = row.timers.persist
  timers_wake_eq : row1.timers.wake.val = min row1.timers.retransmit.val
    (min row1.timers.ack.val (min row1.timers.time_wait.val
      (min row1.timers.persist.val row1.timers.idle.val)))
  isn : row1.isn = row.isn
  isn_chosen_at : row1.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at

theorem waiting_idle_bounds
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
    (hon : row.idle = .On)
    (hkaVal : after.keep_alive_at.val = keepAliveDeadline after)
    (hutVal : after.user_timeout_at.val = userTimeoutDeadline after)
    (hidleVal : after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val) :
    (after.user_timeout_at ≠ seq.FAR → after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
      (after.send.una.val < after.send.max.val ∨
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
  have hnotLt : ¬ after.send.una.val < after.send.max.val := by rw [hunaAfter]; exact Nat.lt_irrefl _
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
      after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val := by
    intro hne
    have hlt := (u64_lt_far_iff _).mpr hne
    rw [hutVal] at hlt
    unfold userTimeoutDeadline at hlt
    dsimp only at hlt
    obtain ⟨h1, hlt⟩ := hite_lt hlt
    obtain ⟨h2, hlt⟩ := hite_lt hlt
    rw [ite_eq_right hnotLt] at hlt
    obtain ⟨h3, _⟩ := hite_lt_else hlt
    refine ⟨fun he => h1 (Or.inl he), hftAfter, ?_, h3.1, h3.2⟩
    rintro ⟨hw0, hpa, hns⟩
    exact h2 ⟨hw0, by rw [hpa], by simpa [beq_iff_eq] using hns⟩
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
    · cases hs : after.state <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
        | exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
  refine ⟨fun hne => by obtain ⟨h1, h2, _, h4, h5⟩ := hutValid hne; exact ⟨h1, h2, Or.inr ⟨h4, h5⟩⟩,
    fun hne => ?_, hidleVal, hkaOff,
    (fun hoff => by rw [hidleEq, hon] at hoff; cases hoff),
    fun _ => ⟨hkaVal, hutVal⟩⟩
  have hidleLt := (u64_lt_far_iff _).mpr hne
  rw [hidleVal] at hidleLt
  have hkaPos : after.keep_alive_at ≠ seq.FAR → after.keep_alive_from.val < after.keep_alive_at.val := by
    intro hkaNe
    obtain ⟨hkaMsNe, _, _⟩ := hkaValid hkaNe
    have hkaLt := (u64_lt_far_iff _).mpr hkaNe
    have hkaGe1 : 1 ≤ after.keep_alive_ms.val := by
      rw [hkaMsEq] at hkaMsNe ⊢
      rcases hkaMs with h | h
      · exact (hkaMsNe h).elim
      · exact h.1
    rw [hkaVal] at hkaLt ⊢
    unfold keepAliveDeadline at hkaLt ⊢
    dsimp only at hkaLt ⊢
    obtain ⟨h1, hkaLt⟩ := hite_lt hkaLt
    rw [ite_eq_right h1]
    by_cases hp : 0 < after.probes_unanswered.val
    · rw [ite_eq_left hp] at hkaLt ⊢
      split_ifs at hkaLt ⊢ <;> omega
    · rw [ite_eq_right hp] at hkaLt ⊢
      split_ifs at hkaLt ⊢ <;> omega
  have hutPos : after.user_timeout_at ≠ seq.FAR → after.last_heard.val < after.user_timeout_at.val := by
    intro hutNe
    obtain ⟨hutMsNe, _, _, _, _⟩ := hutValid hutNe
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
    rw [ite_eq_right hnotLt] at hutLt
    obtain ⟨h3, hutLt⟩ := hite_lt_else hutLt
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnotLt, ite_eq_left h3]
    omega
  constructor
  · refine ⟨by rw [hidleEq]; exact hon, ?_⟩
    by_cases hkaNe : after.keep_alive_at ≠ seq.FAR
    · obtain ⟨h1, h2, h3⟩ := hkaValid hkaNe
      exact Or.inl ⟨hkaNe, h1, h2, h3, hunaAfter.symm⟩
    · have hkaEq : after.keep_alive_at = seq.FAR := Classical.not_not.mp hkaNe
      have hutNe : after.user_timeout_at ≠ seq.FAR := fun h => by
        rw [hkaEq, h] at hidleLt; simp at hidleLt
      obtain ⟨h1, h2, h3, h4, h5⟩ := hutValid hutNe
      exact Or.inr ⟨hutNe, h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · refine ⟨min after.keep_alive_from.val after.last_heard.val,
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

theorem rowPendingReports_r1_mem {B E : Type} (row : conn.Conn B E) (r0 : Report) :
    r0 ∈ rowPendingReports { row with reports := TcpLayerTopTimersTickReturnRows.r1Reports row } ↔
      r0 ∈ rowPendingReports row ∨
        ((!row.retrans.r1_advised &&
          (match row.settings.reports with | .On => true | .Off => false)) = true ∧
          r0 = .excessiveRetransmission) := by
  unfold rowPendingReports TcpLayerTopTimersTickReturnRows.r1Reports
  cases row.retrans.r1_advised <;> cases row.settings.reports <;>
    cases row.reports.r1 <;> cases row.reports.close <;>
    simp <;> tauto

set_option linter.unusedSimpArgs false in
theorem waiting_rowMatchesInc
    {l : List (CallsEv Msg)} {nm : Nat} {p : TcpProtoSpec.Lookup.Pair Address} {netInc : Network}
    {row rowI row1 marked : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {rtt' : fictionet_core.rtt.Tcp} {deadline : U64}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hbounds : HasFourTuple row.state → RowBounds row)
    (hcongClean : HasFourTuple row.state → established inc.agreed inc.proto = true →
      dupAcks inc.agreed (entries inc.log) = 0 ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hft : HasFourTuple row.state) (hopen : IsOpenDataState row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una = row.send.max)
    (hlim : row.send.max.val < seq.LIMIT.val)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hle : row.now.val ≤ now.val) (hpair : p = inc.pair)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netInc 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).agreed
      (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log)
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).start.isReopened)
    (hproto' : (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).proto = inc.proto)
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hrtoVal : rtt'.rto.val = min 60000 (2 * row.rtt.rto.val))
    (hssVal : rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)))
    (hkeepFromLe : row.keep_alive_from.val ≤ row1.keep_alive_from.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ (waitingBackoffEntries row now).map (closeEv nm p)) nm row1
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)) := by
  have hntw : row.state ≠ .TimeWait := isOpenDataState_ne_timeWait hopen
  let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row now
  have hwb_def : waitingBackoffEntries row now = rtoBackoffEntries now.val none false na rep := rfl
  have hwb : entriesB = rtoBackoffEntries now.val none false na rep := rfl
  let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
  have hstarted : phase inc.agreed inc.proto ≠ .start := by
    rw [hm.phase_eq]; unfold rowPhase
    rcases open_cases hopen with hs | hs | hs | hs <;> simp [hs]
  have hkept : ∀ o ∈ backoffKept,
      o.Kept nm l inc (l ++ entriesB.map (closeEv nm inc.pair)) (entriesB.map Ev.entry) := by
    rw [hwb]
    exact backoff_log_kept nm l inc now.val none false na rep hstarted (by
      simpa only [appendOwn_agreed, appendOwn_start, appendOwn_entries, entries_map_entry,
        hwb_def] using hno')
  let waitingChangedParts : List Part :=
    [.keepAliveFrom, .keepAliveOwed, .ecnState, .retransState, .timersRetransmit, .rtt, .ackOwed, .timersAck,
    .congestion]
  have hpartsSame : ∀ part, part ∉ waitingChangedParts → part.Same row row1 := by
    intro part hnot
    cases part <;>
      first
      | exact False.elim (hnot (by decide))
      | { simp only [Part.Same, TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps,
          hwf.state, hwf.send, hwf.rtt_config, hwf.settings, hwf.reopen, hwf.opened,
          hwf.probe_answered, hwf.idle, hwf.keep_alive_ms, hwf.user_timeout_ms,
          hwf.generation, hwf.ends, hwf.bound, hwf.reset, hwf.congestion, hwf.cc, hwf.agreed,
          hwf.send_cold, hwf.recv, hwf.recv_cold, hwf.send_buffer, hwf.recv_buffer,
          hwf.early, hwf.sacked, hwf.karn, hwf.resend, hwf.ecn, hwf.probes_unanswered, hwf.last_heard,
          hwf.outstanding_since, hwf.tw_at_far, hwf.ack_delay_ms, hwf.challenge,
          hwf.tx_base_sum, hwf.tx_max_len, hwf.tos, hwf.hop_limit, hwf.nagle,
          hwf.has_rx_ack_window, hwf.last_rx_ack_window, hwf.ts_recent, hwf.last_ack_sent,
          hwf.timers_time_wait, hwf.now, hwf.probe_at, hle, and_self] }
  rw [hpair]
  refine rowMatchesInc_frame hm hbounds waitingChangedParts hpartsSame backoffKept hkept ?_
  frame_rest
  case listen_sync => exact listen_sync_backoff hft hwf.state
  case tw_una_max =>
    intro htw'; rw [hwf.state] at htw'; exact (hntw htw').elim
  case last_send_rto =>
    intro four _ y _ _ hout _
    have heo0 : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm (hwf.state ▸ four) hiss huna
    change outstanding (sndState inc.agreed inc'.proto) y = true at hout
    have hno : outstanding (sndState inc.agreed inc.proto) y = false := by
      cases ho : outstanding (sndState inc.agreed inc.proto) y with
      | false => rfl
      | true =>
        unfold outstanding at ho
        rw [Bool.and_eq_true] at ho
        by_cases heq : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
        · have h2 := ho.2; rw [heq, UInt32.sub_self] at h2; simp [TcpLayerAcceptable.inRange32_eq] at h2
        · simp [earliestOutstanding, ho.1, heq] at heo0
    rw [hproto', hno] at hout
    cases hout
  case cong_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.send, hwf.congestion, hwf.cc, hwf.send_cold, hwf.resend,
      hwf.agreed, hwf.ends, hwf.has_rx_ack_window, hwf.last_rx_ack_window]
    intro four hest
    have hest0 : established inc.agreed inc.proto = true := by
      change established inc.agreed inc'.proto = true at hest; rwa [hproto'] at hest
    obtain ⟨hdup0, hir0, hle0⟩ := hcongClean four hest0
    have prev := hm.cong_sync four hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at prev ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, hwf.send, hwf.send_cold]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, _, _⟩ := prev
    have heo0 : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm four hiss huna
    have hdup' : dupAcks inc.agreed (entries inc.log ++ entriesB) = 0 := by
      rw [hwb]; exact dupAcks_backoff inc.agreed (entries inc.log) now.val none false na rep
    have hir' : inRecovery inc.agreed (entries inc.log ++ entriesB) = false := by
      rw [hwb]; exact inRecovery_backoff inc.agreed (entries inc.log) now.val none false na rep
    have hloss' : lossEpisode inc.agreed (entries inc.log ++ entriesB) =
        lossEpisode inc.agreed (entries inc.log) := by
      rw [hwb, lossEpisode_backoff inc.agreed (entries inc.log) now.val none false na rep]
      cases hp : lossEpisode inc.agreed (entries inc.log) with
      | mk fst snd => rw [hp] at hle0; dsimp only at hle0; subst hle0; simp [prevAfterTimeout, hp]
    have hrtorec' : rtoRecoveryPoint inc.agreed (entries inc.log ++ entriesB) =
        rtoRecoveryPoint inc.agreed (entries inc.log) := by
      rw [hwb, rtoRecoveryPoint_backoff inc.agreed (entries inc.log) now.val none false na rep]
      change (if (earliestOutstanding inc.agreed inc.proto).isSome then _ else _) = _
      rw [heo0]; rfl
    have hcongNow' : congestionNow (entries inc.log ++ entriesB) = congestionNow (entries inc.log) := by
      rw [hwb]; exact congestionNow_backoff (entries inc.log) now.val none false na rep
    refine ⟨(by rw [hcongNow']; exact c1), c2, c3,
      (by rw [hdup', ← hdup0]; exact c4), (by rw [hdup', ← hdup0]; exact c5),
      (by rw [hir', hloss', ← hir0]; exact c6), (by rw [hir', hloss', ← hir0]; exact c7),
      (fun ep hep => by rw [hloss', hle0] at hep; cases hep),
      (by
        -- a held expiry: RowRecovery.rto_sync puts a standing RecoveryPoint past SND.UNA = SND.MAX,
        -- so there is none
        rw [hrtorec', TcpLayerTopRowRecovery.rtoRecoveryPoint_none_of_idle hm hrec four hest0 hiss huna]
        exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩),
      (by change row.has_rx_ack_window = true ↔ ((rxs inc'.proto).filter _).isEmpty = false; rw [hproto']; exact c10),
      (by intro r hr; change ((rxs inc'.proto).filter _).getLast? = some r at hr; rw [hproto'] at hr; exact c11 r hr),
      (by rw [hloss']; exact c12),
      (fun _ _ _ _ _ _ y hy1 hy2 _ _ => by rw [huna] at hy1; omega),
      rowRepairHistory_after_timer (entries inc.log)
        (backoffRest now.val none false na rep) now.val
        (by rw [appendOwn_entries, entries_map_entry, hwb_def];
            exact congrArg _ (rtoBackoffEntries_eq now.val none false na rep))
        (fun e he x m h => by
          subst h
          rcases restKind_of_mem he with ⟨_, h⟩ | h | h | h <;> cases h)⟩
  case ecn_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.agreed, hwf.ecn, hwf.send]
    intro four
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _, _, _, _⟩ := hm.ecn_sync four
    have markerBound := TcpLayerTier1.waitingFirstReducedUntil_le_ceiling
      row.send (decide (row.send.una = row.send.iss))
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    refine ⟨e1, e2, e3, e4, e5, e6,
      fun _ => by rw [hwb_def]; exact reducedThisWindow_backoff inc.agreed (entries inc.log) now.val none false na rep,
      ?_, by
        rw [hwb_def]
        exact reductionWindow_at_sent
          ((lastReductionOffset_backoff _ _ _ _ _ _ _).trans
            (congrArg some (sentNew_backoff _ _ _ _ _ _ _).symm)) markerBound
          (TcpLayerTopTimersTickDeferredReceipt.waitingBackoff_marker_covers row hiss (by rw [huna]) hlim)⟩
    intro _ i x m hi _ _ _ _ _ _ _ hnoTe
    have hilt : i < (entries inc.log).length := by
      by_contra hge
      have hmem' : Entry.received x m ∈ entriesB := by
        have := List.getElem?_append_right (Nat.not_lt.mp hge) (l₁ := entries inc.log) (l₂ := entriesB)
        rw [this] at hi; exact List.mem_of_getElem? hi
      rw [hwb] at hmem'
      rcases mem_backoff hmem' with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
    have hne := hnoTe (entries inc.log).length hilt
      (by rw [List.length_append, hwb_def, rtoBackoffEntries_eq]; simp)
      (.timerExpired now.val)
      (by rw [List.getElem?_append_right (le_refl _), Nat.sub_self, hwb_def, rtoBackoffEntries_eq]; rfl)
    simp [Entry.ecnHoldExpiry?] at hne
  case cubic_sync =>
    have noOutstanding : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
    have bounds := TcpLayerTopTimersTickRtoRmiLog.cubicCaBounds_quiet_backoff
      inc.agreed (entries inc.log) now.val na rep (by
        change ((earliestOutstanding inc.agreed inc.proto).isSome && _) = false
        rw [noOutstanding]
        rfl)
    intro four live active
    rw [hproto']
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, hwb_def, bounds,
      hwf.settings, hwf.congestion, hwf.send, hwf.cc] at active ⊢
    exact hm.cubic_sync (hwf.state ▸ four) (hwf.state ▸ live) active
  case owed_sync =>
    simp only [Fld.holds, hwf.state, hwf.send, hwf.recv]
    intro four r0 hr0
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq] at hr0
    rcases hm.owed_sync four r0 hr0 with ⟨n, rfl, ha, hle'⟩ | ⟨rfl, ha, next, una, none, iss⟩ | ⟨rfl, hnx⟩
    · exact Or.inl ⟨n, rfl, hwf.ack_owed_mono ha, hle'⟩
    · exact Or.inr (Or.inl ⟨rfl, hwf.ack_owed_mono ha, next, una, hwf.resend.trans none, iss⟩)
    · exact Or.inr (Or.inr ⟨rfl, hnx⟩)
  case alive_sync =>
    simp only [Fld.holds, hwf.state, hwf.send, hwf.probe_answered, hwf.idle,
      hwf.probes_unanswered, hwf.last_heard]
    intro four
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    obtain ⟨c1, c2, c3, c4⟩ := hm.alive_sync four
    refine ⟨c1, fun hon => ?_, c3, by rw [hwf.last_keep_alive]; exact c4⟩
    obtain ⟨d1, d2, d3⟩ := c2 hon
    exact ⟨d1, fun x hx => (d2 x hx).trans hkeepFromLe, fun t0 ht0 => (d3 t0 ht0).trans hkeepFromLe⟩
  case ack_allowance_sync =>
    simp only [Fld.holds, OfferOpens, hwf.state, hwf.agreed, hwf.recv, hwf.recv_cold, hwf.recv_buffer]
    intro four hns
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    obtain ⟨a1, a2, a3⟩ := hm.ack_allowance_sync four hns
    refine ⟨a1, a2, fun ha => ?_⟩
    rcases hwf.ack_owed_imp ha with ho | hf
    · exact a3 ho
    · exact Or.inl (le_trans (hm.ack_timer_unacked four hns hf) a1)
  case ack_owed_read =>
    simp only [Fld.holds, hwf.state]
    intro four hns ha h0 hno
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq] at h0 hno
    rcases hwf.ack_owed_imp ha with ho | hf
    · show ReadSinceAck (entries (Inc.appendOwn inc (entriesB.map Ev.entry)).log)
      rw [appendOwn_entries, entries_map_entry]
      exact readSinceAck_append
        (by rw [hwb]; exact TcpLayerTopTimersRtoRfc.rtoBackoffEntries_noAckSend _ _ _ _ _)
        (hm.ack_owed_read four hns ho h0 hno)
    · have h1 := hm.ack_timer_unacked four hns hf
      have h2 := (hm.ack_allowance_sync four hns).1
      have h0' : (ackAllowance inc.agreed inc.proto).1 = 0 := h0
      omega
  case ack_timer_unacked =>
    exact ack_timer_unacked_backoff hm hwf.state
      (show row1.recv.unacknowledged = row.recv.unacknowledged by rw [hwf.recv])
      hwf.timers_ack_cases
  case tw_retransmit_clear =>
    intro htw'; rw [hwf.state] at htw'; exact (hntw htw').elim
  case retrans_sync =>
    intro _ hlt; rw [hwf.send, huna] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  case rto_sync =>
    rw [hwb_def]
    exact deferred_rto_sync_backoff hm hwf.state hiss huna hdef hrec horig htr0
      (by rw [hwf.rtt, hrtoVal]) (by rw [hwf.rtt, hssVal]) na rep
  case retrans_timer_ge_lastSend =>
    intro _ _ hlt; rw [hwf.send, huna] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  case karn_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.send, hwf.agreed, hwf.karn]
    intro four
    obtain ⟨k1, _⟩ := hm.karn_sync four
    refine ⟨(fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna] at a1; omega),
      (fun _ _ _ _ _ _ _ _ _ _ hy1 hy2 _ => by rw [huna] at hy1; omega),
      (fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna] at a1; omega)⟩
  case stream_closed =>
    show StreamClosed (network (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).pair)
      inc.agreed (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log)
    rw [appendOwn_entries, entries_map_entry, appendOwn_pair, hwb_def]
    -- nothing outstanding (SND.UNA = SND.MAX): the expiry is no `tim` / `cwndTim` trigger
    have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
    exact hm.stream_closed.backoff (by intro h; cases h)
      (fun _ _ hne _ => absurd heo hne) (fun _ _ hne _ => absurd heo hne)

end OpenDueTickPlus

end TcpLayerTopDataArriveDuePlus
