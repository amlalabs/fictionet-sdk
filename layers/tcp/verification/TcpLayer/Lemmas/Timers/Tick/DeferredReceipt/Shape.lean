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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersTickDeferredReceipt: the unified native tick shape for unheld and heldExpiry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail tick_ack_cases)
open TcpLayerTopTimersTickCloseRow (tick_premises bumped_le coldTx_close_row coldRx_close_row
  ringWf_cleared runsInv_cleared)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row ended_of_nextStart_listen)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue backoffKept
  listen_sync_backoff ack_timer_unacked_backoff karn_sync_backoff)
open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 2: Unified native tick shape for `unheld` and `heldExpiry` -/

section UnifiedShape

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unified post-idle, pre-`retransmit_timeout` state produced by `output.Conn.tick`
for both `unheld` (`TickDeferredDue`) and `heldExpiry`
(`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
structure DeferredReady (row rowI ready : conn.Conn Bf Rn) (now : U64) : Prop where
  idle : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now
  fields_eq : ready = rowI ∨ ∃ (mask : U8) (deadline : U64),
    ready = { rowI with
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask } ∧
    (mask.val &&& conn.COLD_DEFERRED.val) = (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    ColdMaskSound ready ∧
    deadline.val = row.retrans.retry_since.val + row.rtt.rto.val
  timer_hold_false : ready.ecn.timer_hold = false
  cold_sound : ColdMaskSound ready
  deferred_bit : (ready.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val)
  limited_bit : (ready.cold_mask.val &&& conn.COLD_LIMITED.val) =
    (rowI.cold_mask.val &&& conn.COLD_LIMITED.val)
  iw_bit : (ready.cold_mask.val &&& conn.COLD_IW.val) =
    (rowI.cold_mask.val &&& conn.COLD_IW.val)

/-- A deferred retry uses only the ECN fields kept by pacing release
before it installs its own reduction marker. -/
theorem DeferredReady.ecn_with_reduction
    {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (prepared : DeferredReady row rowI ready now) (reduced : U64) :
    { ready.ecn with reduced_until := reduced } =
      { row.ecn with timer_hold := false, reduced_until := reduced } := by
  obtain ⟨_, _, _, _, _, _, idle⟩ := idleKept_eq prepared.idle
  rcases prepared.fields_eq with rfl | ⟨_, _, rfl, _⟩
  · rw [idle]
    have clear : row.ecn.timer_hold = false := by
      have clear := prepared.timer_hold_false
      rw [idle] at clear
      exact clear
    cases ecn : row.ecn
    simp only [ecn] at clear ⊢
    simp [clear]
  · simp [idle, TcpLayerTier1.releasedEcn]

/-- Named field equalities between `ready` and `rowI`. -/
structure ReadyFields (ready rowI : conn.Conn Bf Rn) : Prop where
  state : ready.state = rowI.state
  send : ready.send = rowI.send
  retrans : ready.retrans = rowI.retrans
  rtt : ready.rtt = rowI.rtt
  rtt_config : ready.rtt_config = rowI.rtt_config
  settings : ready.settings = rowI.settings
  reports : ready.reports = rowI.reports
  reopen : ready.reopen = rowI.reopen
  opened : ready.opened = rowI.opened
  probe_answered : ready.probe_answered = rowI.probe_answered
  idle : ready.idle = rowI.idle
  keep_alive_ms : ready.keep_alive_ms = rowI.keep_alive_ms
  user_timeout_ms : ready.user_timeout_ms = rowI.user_timeout_ms
  keep_alive_at : ready.keep_alive_at = rowI.keep_alive_at
  user_timeout_at : ready.user_timeout_at = rowI.user_timeout_at
  keep_alive_from : ready.keep_alive_from = rowI.keep_alive_from
  keep_alive_owed : ready.keep_alive_owed = rowI.keep_alive_owed
  timers_ack : ready.timers.ack = rowI.timers.ack
  timers_time_wait : ready.timers.time_wait = rowI.timers.time_wait
  timers_persist : ready.timers.persist = rowI.timers.persist
  timers_idle : ready.timers.idle = rowI.timers.idle
  ack_owed : ready.ack_owed = rowI.ack_owed
  owes : ready.owes = rowI.owes
  now : ready.now = rowI.now
  generation : ready.generation = rowI.generation
  ends : ready.ends = rowI.ends
  bound : ready.bound = rowI.bound
  listener_port : ready.listener_port = rowI.listener_port
  reset : ready.reset = rowI.reset
  congestion : ready.congestion = rowI.congestion
  cc : ready.cc = rowI.cc
  agreed : ready.agreed = rowI.agreed
  send_cold : ready.send_cold = rowI.send_cold
  recv : ready.recv = rowI.recv
  recv_cold : ready.recv_cold = rowI.recv_cold
  send_buffer : ready.send_buffer = rowI.send_buffer
  recv_buffer : ready.recv_buffer = rowI.recv_buffer
  early : ready.early = rowI.early
  sacked : ready.sacked = rowI.sacked
  karn : ready.karn = rowI.karn
  resend : ready.resend = rowI.resend
  ecn_enabled : ready.ecn.enabled = rowI.ecn.enabled
  ecn_ece_owed : ready.ecn.ece_owed = rowI.ecn.ece_owed
  ecn_cwr_owed : ready.ecn.cwr_owed = rowI.ecn.cwr_owed
  probes_unanswered : ready.probes_unanswered = rowI.probes_unanswered
  last_heard : ready.last_heard = rowI.last_heard
  outstanding_since : ready.outstanding_since = rowI.outstanding_since
  tw_at_far : ready.tw_at_far = rowI.tw_at_far
  ack_delay_ms : ready.ack_delay_ms = rowI.ack_delay_ms
  challenge : ready.challenge = rowI.challenge
  tx_base_sum : ready.tx_base_sum = rowI.tx_base_sum
  tx_max_len : ready.tx_max_len = rowI.tx_max_len
  tos : ready.tos = rowI.tos
  hop_limit : ready.hop_limit = rowI.hop_limit
  nagle : ready.nagle = rowI.nagle
  has_rx_ack_window : ready.has_rx_ack_window = rowI.has_rx_ack_window
  last_rx_ack_window : ready.last_rx_ack_window = rowI.last_rx_ack_window
  ts_recent : ready.ts_recent = rowI.ts_recent
  last_ack_sent : ready.last_ack_sent = rowI.last_ack_sent
  last_keep_alive : ready.last_keep_alive = rowI.last_keep_alive

theorem readyFields_of {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) : ReadyFields ready rowI := by
  rcases h.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;>
    exact {
      state := rfl, send := rfl, retrans := rfl, rtt := rfl, rtt_config := rfl,
      settings := rfl, reports := rfl, reopen := rfl, opened := rfl, probe_answered := rfl,
      idle := rfl, keep_alive_ms := rfl, user_timeout_ms := rfl, keep_alive_at := rfl,
      user_timeout_at := rfl, keep_alive_from := rfl, keep_alive_owed := rfl,
      timers_ack := rfl, timers_time_wait := rfl, timers_persist := rfl, timers_idle := rfl,
      ack_owed := rfl, owes := rfl, now := rfl, generation := rfl, ends := rfl, bound := rfl, listener_port := rfl,
      reset := rfl, congestion := rfl, cc := rfl, agreed := rfl, send_cold := rfl, recv := rfl,
      recv_cold := rfl, send_buffer := rfl, recv_buffer := rfl, early := rfl, sacked := rfl,
      karn := rfl, resend := rfl, ecn_enabled := rfl, ecn_ece_owed := rfl, ecn_cwr_owed := rfl,
      probes_unanswered := rfl, last_heard := rfl,
      outstanding_since := rfl, tw_at_far := rfl, ack_delay_ms := rfl, challenge := rfl,
      tx_base_sum := rfl, tx_max_len := rfl, tos := rfl, hop_limit := rfl, nagle := rfl,
      has_rx_ack_window := rfl, last_rx_ack_window := rfl, ts_recent := rfl, last_ack_sent := rfl,
      last_keep_alive := rfl }

/-- Named field equalities between `ready` and the pre-tick `row`. -/
structure ReadyRowFields (ready row : conn.Conn Bf Rn) (now : U64) : Prop where
  state : ready.state = row.state
  send : ready.send = row.send
  retrans : ready.retrans = row.retrans
  rtt : ready.rtt = row.rtt
  rtt_config : ready.rtt_config = row.rtt_config
  next_rtt_config : ready.next_rtt_config = row.next_rtt_config
  settings : ready.settings = row.settings
  reports : ready.reports = row.reports
  reopen : ready.reopen = row.reopen
  opened : ready.opened = row.opened
  probe_answered : ready.probe_answered = row.probe_answered
  idle : ready.idle = row.idle
  keep_alive_ms : ready.keep_alive_ms = row.keep_alive_ms
  user_timeout_ms : ready.user_timeout_ms = row.user_timeout_ms
  now : ready.now = now
  generation : ready.generation = row.generation
  ends : ready.ends = row.ends
  bound : ready.bound = row.bound
  listener_port : ready.listener_port = row.listener_port
  reset : ready.reset = row.reset
  congestion : ready.congestion = row.congestion
  cc : ready.cc = row.cc
  agreed : ready.agreed = row.agreed
  send_cold : ready.send_cold = row.send_cold
  recv : ready.recv = row.recv
  recv_cold : ready.recv_cold = row.recv_cold
  send_buffer : ready.send_buffer = row.send_buffer
  recv_buffer : ready.recv_buffer = row.recv_buffer
  early : ready.early = row.early
  sacked : ready.sacked = row.sacked
  karn : ready.karn = row.karn
  resend : ready.resend = row.resend
  ecn_ece_owed : ready.ecn.ece_owed = row.ecn.ece_owed
  ecn_cwr_owed : ready.ecn.cwr_owed = row.ecn.cwr_owed
  probes_unanswered : ready.probes_unanswered = row.probes_unanswered
  last_heard : ready.last_heard = row.last_heard
  outstanding_since : ready.outstanding_since = row.outstanding_since
  tw_at_far : ready.tw_at_far = row.tw_at_far
  ack_delay_ms : ready.ack_delay_ms = row.ack_delay_ms
  challenge : ready.challenge = row.challenge
  tx_base_sum : ready.tx_base_sum = row.tx_base_sum
  tx_max_len : ready.tx_max_len = row.tx_max_len
  tos : ready.tos = row.tos
  hop_limit : ready.hop_limit = row.hop_limit
  nagle : ready.nagle = row.nagle
  has_rx_ack_window : ready.has_rx_ack_window = row.has_rx_ack_window
  last_rx_ack_window : ready.last_rx_ack_window = row.last_rx_ack_window
  ts_recent : ready.ts_recent = row.ts_recent
  last_ack_sent : ready.last_ack_sent = row.last_ack_sent
  timers_time_wait : ready.timers.time_wait = row.timers.time_wait
  timers_persist : ready.timers.persist = row.timers.persist
  delayed_ack : TcpEffect.DelayedAck row ready
  owes : ready.owes = true
  orphaned : ready.orphaned = row.orphaned
  ended : ready.incarnation.ended = row.incarnation.ended
  flight : ready.flight = row.flight

theorem readyRowFields_of {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) : ReadyRowFields ready row now := by
  obtain ⟨_, _, _, _, _, hda, hrI⟩ := idleKept_eq h.idle
  rcases h.fields_eq with rfl | ⟨_, _, rfl, _⟩
  · exact {
      state := by rw [hrI], send := by rw [hrI], retrans := by rw [hrI], rtt := by rw [hrI],
      rtt_config := by rw [hrI], next_rtt_config := by rw [hrI], settings := by rw [hrI], reports := by rw [hrI],
      reopen := by rw [hrI], opened := by rw [hrI], probe_answered := by rw [hrI],
      idle := by rw [hrI], keep_alive_ms := by rw [hrI], user_timeout_ms := by rw [hrI],
      now := by rw [hrI], generation := by rw [hrI], ends := by rw [hrI], bound := by rw [hrI], listener_port := by rw [hrI],
      reset := by rw [hrI], congestion := by rw [hrI], cc := by rw [hrI], agreed := by rw [hrI],
      send_cold := by rw [hrI], recv := by rw [hrI], recv_cold := by rw [hrI],
      send_buffer := by rw [hrI], recv_buffer := by rw [hrI], early := by rw [hrI],
      sacked := by rw [hrI], karn := by rw [hrI], resend := by rw [hrI],
      ecn_ece_owed := by rw [hrI], ecn_cwr_owed := by rw [hrI],
      probes_unanswered := by rw [hrI], last_heard := by rw [hrI],
      outstanding_since := by rw [hrI], tw_at_far := by rw [hrI], ack_delay_ms := by rw [hrI],
      challenge := by rw [hrI], tx_base_sum := by rw [hrI], tx_max_len := by rw [hrI],
      tos := by rw [hrI], hop_limit := by rw [hrI], nagle := by rw [hrI],
      has_rx_ack_window := by rw [hrI], last_rx_ack_window := by rw [hrI],
      ts_recent := by rw [hrI], last_ack_sent := by rw [hrI],
      timers_time_wait := by rw [hrI], timers_persist := by rw [hrI],
      delayed_ack := match hda with
        | .kept (ack_owed := a) (timer := t) => .kept a t
        | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
            (ack_owed := a) (timer := t) => .owedNow e f d a t,
      owes := by rw [hrI], orphaned := by rw [hrI], ended := by rw [hrI], flight := by rw [hrI] }
  · exact {
      state := by rw [hrI], send := by rw [hrI], retrans := by rw [hrI], rtt := by rw [hrI],
      rtt_config := by rw [hrI], next_rtt_config := by rw [hrI], settings := by rw [hrI], reports := by rw [hrI],
      reopen := by rw [hrI], opened := by rw [hrI], probe_answered := by rw [hrI],
      idle := by rw [hrI], keep_alive_ms := by rw [hrI], user_timeout_ms := by rw [hrI],
      now := by rw [hrI], generation := by rw [hrI], ends := by rw [hrI], bound := by rw [hrI], listener_port := by rw [hrI],
      reset := by rw [hrI], congestion := by rw [hrI], cc := by rw [hrI], agreed := by rw [hrI],
      send_cold := by rw [hrI], recv := by rw [hrI], recv_cold := by rw [hrI],
      send_buffer := by rw [hrI], recv_buffer := by rw [hrI], early := by rw [hrI],
      sacked := by rw [hrI], karn := by rw [hrI], resend := by rw [hrI],
      ecn_ece_owed := by rw [hrI]; rfl, ecn_cwr_owed := by rw [hrI]; rfl,
      probes_unanswered := by rw [hrI], last_heard := by rw [hrI],
      outstanding_since := by rw [hrI], tw_at_far := by rw [hrI], ack_delay_ms := by rw [hrI],
      challenge := by rw [hrI], tx_base_sum := by rw [hrI], tx_max_len := by rw [hrI],
      tos := by rw [hrI], hop_limit := by rw [hrI], nagle := by rw [hrI],
      has_rx_ack_window := by rw [hrI], last_rx_ack_window := by rw [hrI],
      ts_recent := by rw [hrI], last_ack_sent := by rw [hrI],
      timers_time_wait := by rw [hrI], timers_persist := by rw [hrI],
      delayed_ack := match hda with
        | .kept (ack_owed := a) (timer := t) => .kept a t
        | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
            (ack_owed := a) (timer := t) => .owedNow e f d a t,
      owes := by rw [hrI], orphaned := by rw [hrI], ended := by rw [hrI], flight := by rw [hrI] }

/-- The ready row keeps the ISS choice. -/
theorem ready_isn {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) : ready.isn = row.isn := by
  obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq h.idle
  rcases h.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]

theorem ready_isn_chosen_at {row rowI ready : conn.Conn Bf Rn} {now : U64}
    (h : DeferredReady row rowI ready now) :
    ready.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
  obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq h.idle
  rcases h.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]

/-- Native tick decomposition for `unheld` (`TickDeferredDue`). -/
theorem tick_deferred_unheld_shape_exact
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (hnow : now = clk)
    (branch : TickDeferredDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.send.una = row.send.max ∧
    ∃ (rowI ready rowRto : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
      DeferredReady row rowI ready now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (let reached := (rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val) ∧
          (rowRto.send_buffer.len.val - (rowRto.send.next.val - rowRto.send.una.val) = 0 ∨
           rowRto.send.max ≠ rowRto.send.una ∨ rowRto.state = .SynSent ∨ rowRto.state = .SynReceived)
       (reached → persist = seq.FAR) ∧ (¬ reached → persist = rowRto.timers.persist)) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  have htw := branch.time_wait_not_due
  have hwake := branch.wake_due
  have hnoIdle := branch.idle_kept
  have hret := branch.retransmit_due
  have hnoOut := branch.no_outstanding
  have hnoHold := branch.timer_unheld
  have hft : HasFourTuple row.state :=
    TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl hwake)
  have hfr := inv.slot_wf.connected
  obtain ⟨_, _, hunaNext, hnextMax, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hrm, _⟩ := hfr hft
  have hntw : row.state ≠ .TimeWait := fun ht => by
    have hfar := hrm.tw_retransmit_clear ht
    rw [hfar] at hret; exact Nat.lt_irrefl _ hret.2
  have huna : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
  have hle : row.now.val ≤ now.val := by rw [hnow]; exact inv.row_now_le
  have hbump : (if row.now.val < now.val then now else row.now) = now := by
    split
    · rfl
    · exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := tick_premises inv hft
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  obtain ⟨row', htick, _, _, _, hwk⟩ := hspec
  obtain rfl : after = row' := ok_inj (run.symm.trans htick)
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwk
    ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl hwake), htw, branch.orphan_not_due⟩
  obtain ⟨closed', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { ({ row with now := if row.now.val < now.val then now else row.now } : conn.Conn Bf Rn) with
      owes := true } now p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI))
  have hcf0 : closed = false := by
    cases hc : closed
    · rfl
    · exfalso
      obtain ⟨hreach, _⟩ := hct' hc
      rcases hreach with (⟨_, hle1, hlt1, _⟩ | hfar) | hka
      · exact hnoIdle.1 ⟨hle1, hlt1⟩
      · rw [hbump] at hfar
        have hfar0 : TcpLayerTopTimersTickRow.idleUtAtFar row now := by
          simpa [TcpLayerTopTimersTickRow.idleUtAtFar] using hfar
        exact hnoIdle.2.1 hfar0
      · exact hnoIdle.2.2 hka.1
  have hidl' : alive.Conn.idle_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ({ row with now := now, owes := true } : conn.Conn Bf Rn)
      now = ok (false, rowI) := by
    rw [hbump, hcf0] at hidl; exact hidl
  have hk : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now :=
    (TcpLayerTopTimersTickCalmIdle.idle_due_kept
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now p1
      (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10) hidl').1
  obtain ⟨rowRto, hrtoRun, ack, ackAt, persist, wake, hack, hpers, hw, hafter⟩ := hcf hcf0
  have idleFields := idleKept_fields hk
  have fecn := idleFields.ecn
  have fret := idleFields.timers_retransmit
  have hretI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [fret]; exact hret
  have hnoHoldI : rowI.ecn.timer_hold = false := by rw [fecn]; exact hnoHold
  rw [ite_eq_left hretI] at hrtoRun
  simp only [hnoHoldI, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hrtoRun
  have hsoundI : ColdMaskSound rowI := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hk
    exact inv.cold_mask_sound
  refine ⟨hft, hntw, huna, rowI, rowI, rowRto, ack, ackAt, persist, wake,
    ⟨hk, Or.inl rfl, hnoHoldI, hsoundI, rfl, rfl, rfl⟩, hrtoRun, hack, ?_, hw, hafter⟩
  refine ⟨?_, ?_⟩
  · intro reached
    simpa only [ite_eq_left reached] using hpers
  · intro notReached
    simpa only [ite_eq_right notReached] using hpers

/-- Native retry with the exact persist-settlement guard. The persist result can be used without inspecting its guard. -/
theorem tick_deferred_unheld_shape
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (hnow : now = clk)
    (branch : TickDeferredDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.send.una = row.send.max ∧
    ∃ (rowI ready rowRto : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
      DeferredReady row rowI ready now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (persist = seq.FAR ∨ persist = rowRto.timers.persist) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨four, notTw, noFlight, idleRow, ready, rowRto, ack, ackAt, persist, wake,
    prepared, retried, ackStep, persistStep, wakeStep, settled⟩ :=
    tick_deferred_unheld_shape_exact inv hnow branch run
  refine ⟨four, notTw, noFlight, idleRow, ready, rowRto, ack, ackAt, persist, wake,
    prepared, retried, ackStep, ?_, wakeStep, settled⟩
  rcases Classical.em _ with reached | notReached
  · exact Or.inl (persistStep.1 reached)
  · exact Or.inr (persistStep.2 notReached)

/-- Native tick decomposition for `heldExpiry`
(`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
theorem tick_deferred_heldExpiry_shape_exact
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (hnow : now = clk)
    (branch : TickHeldDeferred row now ∧ DeferredDeadlineDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.send.una = row.send.max ∧
    ∃ (rowI ready rowRto : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
      DeferredReady row rowI ready now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (let reached := (rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val) ∧
          (rowRto.send_buffer.len.val - (rowRto.send.next.val - rowRto.send.una.val) = 0 ∨
           rowRto.send.max ≠ rowRto.send.una ∨ rowRto.state = .SynSent ∨ rowRto.state = .SynReceived)
       (reached → persist = seq.FAR) ∧ (¬ reached → persist = rowRto.timers.persist)) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨⟨hrel, hdef⟩, hdue⟩ := branch
  have hft : HasFourTuple row.state :=
    TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl hrel.wake_due)
  have hfr := inv.slot_wf.connected
  obtain ⟨_, _, hunaNext, hnextMax, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hrm, _⟩ := hfr hft
  have hntw : row.state ≠ .TimeWait := fun ht => by
    have hfar := hrm.tw_retransmit_clear ht
    have hlt := hrel.retransmit_due.2
    rw [hfar] at hlt; exact Nat.lt_irrefl _ hlt
  have hnoOut : ¬ row.send.una.val < row.send.max.val := hrel.no_outstanding
  have huna : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
  obtain ⟨_, rowI, rowRto, ack, ackAt, persist, wake, hk, hrelRun, hack, hpers, hw, hafter⟩ :=
    TcpLayerTopTimersTickEcnShape.tick_ecn_shape_native_exact _ _ _ _ inv hnow hrel run
  have hdefI : rowI.retrans.first_handoff = .Deferred := by
    rw [(idleKept_fields hk).retrans]; exact hdef
  obtain ⟨mask, deadline, hdeadVal, hrefRun, hrelStep⟩ :=
    TcpLayerTopTimersTickRto.tickEcnRelease_deferred_step
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowI now hdefI
  have hdead : deadline.val = row.retrans.retry_since.val + row.rtt.rto.val := by
    rw [hdeadVal, (idleKept_fields hk).retrans,
      (idleKept_fields hk).rtt,
      Nat.min_eq_left (Nat.le_of_lt hdue.2)]
  have hreached : deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val := by
    rw [hdead]; exact hdue
  rw [ite_eq_left hreached, hrelRun] at hrelStep
  unfold TcpLayerTopTimersTickRto.deferredReleaseEcn at hrelStep hrefRun
  rw [ite_eq_left hreached] at hrelStep hrefRun
  obtain ⟨maskSpec, hrefSpec, hbitSpec⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowI with
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI,
      incarnation.timers.retransmit := deadline }
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound _ _ _ _ _ _ hrefRun).2
  have hmaskEq : mask = maskSpec := by
    have heq := ok_inj (hrefRun.symm.trans hrefSpec)
    exact congrArg (fun c : conn.Conn Bf Rn => c.incarnation.cold_mask) heq
  have hbit : (mask.val &&& conn.COLD_DEFERRED.val) =
      (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hmaskEq]; exact hbitSpec
  let ready : conn.Conn Bf Rn := { rowI with
    incarnation.ecn := TcpLayerTier1.releasedEcn rowI,
    incarnation.timers.retransmit := deadline,
    incarnation.cold_mask := mask }
  exact ⟨hft, hntw, huna, rowI, ready, rowRto, ack, ackAt, persist, wake,
    ⟨hk, Or.inr ⟨mask, deadline, rfl, hbit, hsound, hdead⟩, rfl, hsound, hbit,
      (have h := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of _ _ _ _ _ mask hrefRun; h),
      (have h := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of _ _ _ _ _ mask hrefRun; h)⟩,
    hrelStep.symm, hack, hpers, hw, hafter⟩

/-- Native release and retry with the exact persist-settlement guard. The persist result can be used without inspecting its guard. -/
theorem tick_deferred_heldExpiry_shape
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (hnow : now = clk)
    (branch : TickHeldDeferred row now ∧ DeferredDeadlineDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok after) :
    HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.send.una = row.send.max ∧
    ∃ (rowI ready rowRto : conn.Conn Bf Rn) (ack : Bool) (ackAt persist wake : U64),
      DeferredReady row rowI ready now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto ∧
      (if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack) ∧
      (persist = seq.FAR ∨ persist = rowRto.timers.persist) ∧
      wake.val = min rowRto.timers.retransmit.val
        (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))) ∧
      after = { rowRto with
        incarnation.ack_owed := ack,
        incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨four, notTw, noFlight, idleRow, ready, rowRto, ack, ackAt, persist, wake,
    prepared, retried, ackStep, persistStep, wakeStep, settled⟩ :=
    tick_deferred_heldExpiry_shape_exact inv hnow branch run
  refine ⟨four, notTw, noFlight, idleRow, ready, rowRto, ack, ackAt, persist, wake,
    prepared, retried, ackStep, ?_, wakeStep, settled⟩
  rcases Classical.em _ with reached | notReached
  · exact Or.inl (persistStep.1 reached)
  · exact Or.inr (persistStep.2 notReached)

end UnifiedShape

#print axioms tick_deferred_unheld_shape

#print axioms tick_deferred_heldExpiry_shape

end TcpLayerTopTimersTickDeferredReceipt
