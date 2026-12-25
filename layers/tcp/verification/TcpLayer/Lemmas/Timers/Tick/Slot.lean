import TcpLayer.Inv.TopInv.RtoFloor
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickSlot`): the invariant facts of one row slot

`SlotInv` gathers, for one row slot `i` holding `row`, every clause of `TcpTopInv`
that speaks of that slot alone (`RowsInv`, `NotBeforeInv`, `DueInv`, and the per-row
parts of `ClockInv` and `HostQueueInv`), with the host clock `clk`, `reports_owed`
`ro` and `advice_owed` `ao` as parameters. `slotInv_of_rel` reads it off the
invariant; `TcpLayerTopTimersTickFrame` puts a changed row back.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The row at slot `i` is live and matches the last incarnation `inc` of its record. -/
def ActiveAt (deviceMtu : Aeneas.Std.U32) {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (i : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state ≠ .Closed ∧
  (cs (slotRecordId i row)).getLast? = some inc ∧
  RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc

theorem activeRowInc_iff {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} :
    ActiveRowInc deviceMtu mem laws s cs l i row inc ↔ SlotSome mem s i row ∧ ActiveAt deviceMtu laws cs l i row inc :=
  Iff.rfl


/-- Every clause of the invariant about slot `i` holding `row`. -/
structure SlotInv {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (clk : U64) (ro ao : Bool)
    (i : Usize) (row : conn.Conn Bf Rn)
    : Prop extends RowClauses laws config key row where
  row_now_le : row.now.val ≤ clk.val
  row_ecn_hold_clock : EcnHoldClock row clk
  row_fresh_isn : FreshIsnClock key row clk
  reports_owed_sound : ro = false → row.reports.pending = false
  advice_owed_sound : ao = false → row.retrans.negative_advice_owed = false
  slot_wf :
    RowSlotWf deviceMtu laws config (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row
  reopen_saved_sync : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    row.reopen.from_tw = true →
    row.state = .SynReceived ∧ row.opened = conn.Opened.Passive ∧ ReopenSeatIss row
  rto_floor : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    row.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + rtoFloorOf row) seq.FAR.val ≤ row.timers.retransmit.val
  persist_floor : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    row.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val
  persist_at_una : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    PersistWake clk row
  time_wait_exact : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    row.state = .TimeWait →
    row.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row.incarnation.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only :
    ClosingTimerInactive row →
    row.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = false
  user_timeout_valid :
    row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row.state ∧
    (row.send.una.val < row.send.max.val ∨
     (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  idle_positive_and_eligible :
    row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
    ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < row.timers.idle.val
  idle_deadlines_exact :
    row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧
      row.user_timeout_at = seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row) ∧
    KaOwedDue row
  rtt_min_floor :
    1000 ≤ row.rtt_config.minimum.val ∧
    row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  timers_wake_eq :
    row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))

  owed_conn_replies : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] →
    RowReadyOrDeferred row ∨ SynAckHeld row inc clk
  active_open_syn_due : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    row.state = .SynSent → row.send.next = row.send.iss →
    RowReadyOrDeferred row ∨
    (row.send.una.val < row.send.max.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val))
  ack_deadline_armed : ∀ inc idx rx, ActiveAt deviceMtu laws cs l i row inc →
    inc.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ row.owes = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l (slotRecordId i row) rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ clk.val)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  unacked_rto_armed : ∀ inc t0, ActiveAt deviceMtu laws cs l i row inc →
    TcpProtoSpec.earliestOutstanding inc.agreed inc.proto = some t0 →
    row.send.una.val < row.send.max.val ∧
    (RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
      RtoProgressClock row clk)
  unacked_retransmit_armed : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    row.send.una.val < row.send.max.val →
    row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row clk ∨
      row.state = .Listen
  zwp_armed : ∀ inc b, ActiveAt deviceMtu laws cs l i row inc →
    TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0) →
    0 < row.send_buffer.len.val →
    (row.send.una = row.send.next →
      RowReadyOrDeferred row ∨ row.timers.persist ≠ seq.FAR ∨
        (row.send.una.val < row.send.max.val ∧ row.timers.retransmit ≠ seq.FAR) ∨
        RtoProgressClock row clk) ∧
    (row.send.una.val < row.send.next.val →
      RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock row clk)
  window_waits : ∀ inc, ActiveAt deviceMtu laws cs l i row inc → WindowWaits row inc.agreed (entries inc.log)
  fin_queued_progress : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row ∨
    row.send.una.val < row.send.max.val ∨
    QueuedOutputTimer row clk
  fin_queued_ready : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    row.send.una = row.send.max →
    row.send_buffer.len = 0#usize →
    row.ecn.timer_hold = false →
    RowReadyOrDeferred row ∨ WindowShut row.send
  text_kept : ∀ inc, ActiveAt deviceMtu laws cs l i row inc → TextKept row
  resend_kept : ∀ inc, ActiveAt deviceMtu laws cs l i row inc → ResendKept row inc clk
  unsent_progress : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    HasFourTuple row.state →
    row.state ≠ .SynSent →
    0 < row.send_buffer.len.val →
    row.send.una = row.send.max →
    RowReadyOrDeferred row ∨
    QueuedOutputTimer row clk
  pending_reset_tracked :
    row.reset ≠ conn.Reset.None → row.owes = true
  pending_report_pullable : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
    ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) →
    row.reports.pending = true ∧ ro = true


section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Settling includes the shared closing deadline. -/
theorem SlotInv.wake_le_time_wait {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) :
    row.timers.wake.val ≤ row.timers.time_wait.val := by
  rw [slot.timers_wake_eq]
  exact (Nat.min_le_right ..).trans ((Nat.min_le_right ..).trans (Nat.min_le_left ..))

/-- The connected-row facts of a four-tuple slot. -/
theorem SlotInv.connected {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (four : HasFourTuple row.state) :
    ConnectedRowWf deviceMtu laws (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row :=
  slot.slot_wf.connected four

/-- `DueInv` from the slot facts of every present slot. -/
theorem dueInv_of_slots {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (slots : ∀ i row, SlotSome mem s i row →
      SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed i row) :
    DueInv deviceMtu mem laws s cs l where
  owed_conn_replies := fun i row inc here => (slots i row here.1).owed_conn_replies inc here.2
  active_open_syn_due := fun i row inc here => (slots i row here.1).active_open_syn_due inc here.2
  ack_deadline_armed := fun i row inc idx rx here => (slots i row here.1).ack_deadline_armed inc idx rx here.2
  unacked_rto_armed := fun i row inc t0 here => (slots i row here.1).unacked_rto_armed inc t0 here.2
  unacked_retransmit_armed := fun i row inc here => (slots i row here.1).unacked_retransmit_armed inc here.2
  zwp_armed := fun i row inc edge here => (slots i row here.1).zwp_armed inc edge here.2
  window_waits := fun i row inc here => (slots i row here.1).window_waits inc here.2
  fin_queued_progress := fun i row inc here => (slots i row here.1).fin_queued_progress inc here.2
  fin_queued_ready := fun i row inc here => (slots i row here.1).fin_queued_ready inc here.2
  text_kept := fun i row inc here => (slots i row here.1).text_kept inc here.2
  resend_kept := fun i row inc here => (slots i row here.1).resend_kept inc here.2
  unsent_progress := fun i row inc here => (slots i row here.1).unsent_progress inc here.2
  pending_reset_tracked := fun i row slot => (slots i row slot).pending_reset_tracked
  pending_report_pullable := fun i row inc here => (slots i row here.1).pending_report_pullable inc here.2

/-- The slot facts of every present slot, read off the invariant groups. -/
theorem slotInv_of_invs {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)}
    (hci : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (hq : HostQueueInv mem laws s l)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdue : DueInv deviceMtu mem laws s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (hs : SlotSome mem s i row) :
    SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed i row where
  row_now_le := hci.row_now_le i row hs
  row_ecn_hold_clock := hci.row_ecn_hold_clock i row hs
  row_fresh_isn := hci.row_fresh_isn i row hs
  reports_owed_sound := fun h => hq.reports_owed_sound h i row hs
  advice_owed_sound := fun h => hq.advice_owed_sound h i row hs
  cold_mask_sound := hRows.cold_mask_sound i row hs
  live_no_reset := hRows.live_no_reset i row hs
  live_no_close_report := hRows.live_no_close_report i row hs
  est_fin_none := hRows.est_fin_none i row hs
  est_recv_fin := hRows.est_recv_fin i row hs
  closed_fin_none := hRows.closed_fin_none i row hs
  iss_lt := hRows.iss_lt i row hs
  rx_shift_eq := hRows.rx_shift_eq i row hs
  retrans_limits_wf := hRows.retrans_limits_wf i row hs
  next_rtt_default := hRows.next_rtt_default i row hs
  syn_una_iss_sync := hRows.syn_una_iss_sync i row hs
  ts_offset_sync := hRows.ts_offset_sync i row hs
  receive_shift_sync := hRows.receive_shift_sync i row hs
  pre_sync_clean := hRows.pre_sync_clean i row hs
  send_max_le_buf := hRows.send_max_le_buf i row hs
  slot_wf := hRows.slot_wf i row hs
  reopen_saved_sync := fun inc ha => hRows.reopen_saved_sync i row inc ⟨hs, ha⟩
  rto_floor := fun inc ha => hnb.rto_floor i row inc ⟨hs, ha⟩
  persist_floor := fun inc ha => hnb.persist_floor i row inc ⟨hs, ha⟩
  persist_at_una := fun inc ha => hnb.persist_at_una i row inc ⟨hs, ha⟩
  time_wait_exact := fun inc ha => hnb.time_wait_exact i row inc ⟨hs, ha⟩
  time_wait_only := hnb.time_wait_only i row hs
  user_timeout_valid := hnb.user_timeout_valid i row hs
  idle_positive_and_eligible := hnb.idle_positive_and_eligible i row hs
  idle_deadlines_exact := hnb.idle_deadlines_exact i row hs
  rtt_min_floor := hnb.rtt_min_floor i row hs
  timers_wake_eq := hnb.timers_wake_eq i row hs
  owed_conn_replies := fun inc ha => hdue.owed_conn_replies i row inc ⟨hs, ha⟩
  active_open_syn_due := fun inc ha => hdue.active_open_syn_due i row inc ⟨hs, ha⟩
  ack_deadline_armed := fun inc idx rx ha => hdue.ack_deadline_armed i row inc idx rx ⟨hs, ha⟩
  unacked_rto_armed := fun inc t0 ha => hdue.unacked_rto_armed i row inc t0 ⟨hs, ha⟩
  unacked_retransmit_armed := fun inc ha => hdue.unacked_retransmit_armed i row inc ⟨hs, ha⟩
  zwp_armed := fun inc b ha => hdue.zwp_armed i row inc b ⟨hs, ha⟩
  window_waits := fun inc ha => hdue.window_waits i row inc ⟨hs, ha⟩
  fin_queued_progress := fun inc ha => hdue.fin_queued_progress i row inc ⟨hs, ha⟩
  fin_queued_ready := fun inc ha => hdue.fin_queued_ready i row inc ⟨hs, ha⟩
  text_kept := fun inc ha => hdue.text_kept i row inc ⟨hs, ha⟩
  resend_kept := fun inc ha => hdue.resend_kept i row inc ⟨hs, ha⟩
  unsent_progress := fun inc ha => hdue.unsent_progress i row inc ⟨hs, ha⟩
  pending_reset_tracked := hdue.pending_reset_tracked i row hs
  pending_report_pullable := fun inc ha => hdue.pending_report_pullable i row inc ⟨hs, ha⟩

end

end TcpLayerTopTimersTickSlot
