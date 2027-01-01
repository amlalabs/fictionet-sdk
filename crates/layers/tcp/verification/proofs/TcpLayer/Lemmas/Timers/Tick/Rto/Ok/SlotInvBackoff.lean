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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Lemmas.Timers.Retransmit.RtoReads

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickRtoShape (CongestionBackoff RtoR2Hit)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickReads (extendMany extendMany_log)
open TcpLayerTopTimersTickRto (rtoExpiryCount)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

/-- The live slot keeps its storage and sequence geometry through the actual
backoff. Its new incarnation is the one installed by the host step. -/
theorem slot_wf_backoff {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (last : (cs' (slotRecordId i row)).getLast? = some inc)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc) :
    TcpLayerTopCloseFrame.SlotWf laws config deviceMtu cs' (l ++ es) i row := by
  obtain ⟨_, backoffRun⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have four := backoffRun.four_tuple
  have unaSince := backoffRun.effects.stall_origins
  have probeSince := backoffRun.effects.probe_since
  have next := backoffRun.effects.next_send
  have fields := backoffRun.effects.host
  have kept := backoffRun.effects.preserved
  have state : row.state = r.state := kept .state (by decide)
  have live : HasFourTuple row.state := state.symm ▸ four
  have sendBuf : row.send_buffer = r.send_buffer := kept .sendBuffer (by decide)
  have recvBuf : row.recv_buffer = r.recv_buffer := kept .recvBuffer (by decide)
  have early : row.early = r.early := kept .recvEarly (by decide)
  have una : row.send.una = r.send.una := kept .sendUna (by decide)
  have maxSent : row.send.max = r.send.max := kept .sendMax (by decide)
  have iss : row.send.iss = r.send.iss := kept .sendIss (by decide)
  have window : row.send.window = r.send.window := kept .sendWindow (by decide)
  have maxWindow : row.send.max_window = r.send.max_window := kept .sendMaxWindow (by decide)
  have agreed : row.agreed = r.agreed := kept .agreed (by decide)
  have recvNext : row.recv.next = r.recv.next := kept .recvNext (by decide)
  have recvEdge : row.recv.edge = r.recv.edge := kept .recvEdge (by decide)
  have irs : row.recv.irs = r.recv.irs := kept .recvIrs (by decide)
  have fin : row.send.fin = r.send.fin := kept .sendFin (by decide)
  have lastHeard : row.last_heard = r.last_heard := kept .lastHeard (by decide)
  have outstanding : row.retrans.retry_since = r.retrans.retry_since := kept .retrySince (by decide)
  have nextUna : row.send.next = r.send.una := by rw [next]; split <;> simp_all
  have timeForward : r.now.val ≤ row.now.val := by rw [fields.clock_eq]; exact slot.row_now_le
  have recvRing := slot.slot_wf.recv_ring
  have sendRing := slot.slot_wf.send_ring
  have recvCap := slot.slot_wf.recv_storage
  have sendCap := slot.slot_wf.send_storage
  have orphaned : row.orphaned = r.orphaned := kept .orphaned (by decide)
  have stored := slot.slot_wf.stored.kept (next := row)
    (by simp only [TcpLayerTopStart.placesOf, recvBuf, sendBuf, early, fields.sacked_eq])
    fun ⟨gone, over⟩ => ⟨orphaned.trans gone, state ▸ over⟩
  have recvRuns := slot.slot_wf.early_runs
  have ackDelay := slot.slot_wf.ack_delay_le
  have challenge := slot.slot_wf.challenge_le
  have keepAlive := slot.slot_wf.keep_alive_ms_ok
  have userTimeout := slot.slot_wf.user_timeout_ms_ok
  have kaIntvl := slot.slot_wf.keep_alive_intvl_ms_ok
  have kaProbes := slot.slot_wf.keep_alive_probes_ok
  have idle := slot.slot_wf.idle_off_iff
  have bounds := slot.slot_wf.connected
  have sack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row := by
    unfold TcpLayerSackInv.SackBoardInv
    rw [fields.sacked_eq]
    exact TcpLayerSackInv.runs_clear_inv
      (runsLaw laws) r.sacked _ (row.send.una.val + 1) row.send.max.val rfl
  refine ⟨recvBuf.symm ▸ recvRing, sendBuf.symm ▸ sendRing, recvBuf.symm ▸ recvCap,
    sendBuf.symm ▸ sendCap, stored, sack, ?_, fields.ack_delay_eq.symm ▸ ackDelay,
    by rw [fields.challenge_eq, (backoff_kept slot branch run).1]; exact challenge, ?_, ?_, ?_, ?_, ?_,
    fun closed => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft live closed).elim,
    fun listening => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft live listening).elim, ?_,
    by rw [backoffRun.effects.flight, iss, una, maxSent, sendBuf]; exact slot.slot_wf.flight.cancelled,
    slot.slot_wf.initial_none.of_frame iss fields.iw_sent_eq (by rw [maxSent]),
    .of_four live, by rw [fields.handoff_eq, una, maxSent]; exact slot.slot_wf.deferred_first⟩
  · rwa [early, recvNext, recvEdge, recvBuf]
  · exact (kept .keepAliveMs (by decide) : row.keep_alive_ms = r.keep_alive_ms).symm ▸ keepAlive
  · exact (kept .userTimeoutMs (by decide) : row.user_timeout_ms = r.user_timeout_ms).symm ▸ userTimeout
  · rw [(backoff_kept slot branch run).1]; exact kaIntvl
  · rw [(backoff_kept slot branch run).1]; exact kaProbes
  · rw [(kept .idle (by decide) : row.idle = r.idle),
      (kept .keepAliveMs (by decide) : row.keep_alive_ms = r.keep_alive_ms),
      (kept .userTimeoutMs (by decide) : row.user_timeout_ms = r.user_timeout_ms)]
    exact idle
  · intro _
    have w := bounds four
    have ends : row.ends = r.ends := kept .ends (by decide)
    have checksumAfter : TxChecksumAndMtuOk row := by
      simpa only [TxChecksumAndMtuOk, ends, fields.tx_base_sum_eq, fields.tx_max_len_eq] using w.tx_checksum_mtu
    refine
      { iss_min := ?_,
        iss_le_una := ?_,
        una_le_next := ?_,
        next_le_max := ?_,
        max_lt_limit := ?_,
        send_room := ?_,
        send_window_limit := ?_,
        max_window_limit := ?_,
        send_shift_le := ?_,
        receive_shift_le := ?_,
        irs_min := ?_,
        irs_le_next := ?_,
        next_le_edge := ?_,
        window_limit := ?_,
        window_fits_shift := ?_,
        edge_lt_limit := ?_,
        config_valid := ?_,
        estimate_bounded := ?_,
        rto_min := ?_,
        rto_max := ?_,
        keep_alive_from := ?_,
        una_since := ?_,
        retry_since := ?_,
        last_heard := ?_,
        tx_checksum_mtu := ?_,
        congestion_wf := ?_,
        fin_sent := ?_,
        window_storage := ?_,
        probe_since := ?_,
        matched := ⟨inc, last, matched, ?_⟩ }
    all_goals try simp only [iss, una, nextUna, maxSent, window, maxWindow, agreed, recvNext, recvEdge, irs,
      fields.rtt_config_eq, fields.clock_eq, unaSince.1, outstanding, lastHeard, fin, recvBuf,
      sendBuf, probeSince, Nat.le_refl, true_and]
    exacts [w.iss_min, w.iss_le_una, Nat.le_of_lt branch.outstanding, w.max_lt_limit,
      ⟨w.send_room.1, by
        have h6 := w.send_room.2
        rw [isnRoom_congr fields.isn_eq]
        unfold sendEnd textStart at h6 ⊢
        rw [iss, una, fin, sendBuf]
        exact h6⟩, w.send_window_limit, w.max_window_limit, w.send_shift_le, w.receive_shift_le,
      w.irs_min, w.irs_le_next, w.next_le_edge,
      w.window_limit, w.window_fits_shift, w.edge_lt_limit, w.config_valid, fields.rtt_bounded,
      fields.rto_lower, fields.rto_upper, fields.keep_alive_from_le,
      w.una_since.trans slot.row_now_le, w.retry_since.trans slot.row_now_le,
      w.last_heard.trans slot.row_now_le, checksumAfter,
      fields.congestion_wf, by simpa only [textStart, iss, una] using w.fin_sent, w.window_storage,
      w.probe_since.imp id (fun le => le.trans slot.row_now_le),
      by obtain ⟨_, _, _, g⟩ := w.matched; rw [fields.generation_eq]; exact g]

/-- The actual live timeout installs a well-formed, ready slot whose
incarnation is the one extended by the host write. `counted`: past our SYN the time of the first timeout runs, so the
timeout counts (`RowRecovery.una_since_far`). -/
theorem slot_inv_backoff {s s' : Tcp M Bf Rn Rw Ow}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {init : List (Inc Msg)}
    {clk : U64} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk s.reports_owed s.advice_owed i r)
    (branch : TickRtoBackoff r clk) (counted : r.send.una ≠ r.send.iss → r.retrans.retry_since ≠ seq.FAR)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r clk = ok row)
    (reports : s'.reports_owed = (row.reports.pending || s.reports_owed))
    (advice : s'.advice_owed = (row.retrans.negative_advice_owed || s.advice_owed))
    (step : let es := rtoEntries inc r row.congestion clk
      TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l
        (es.map (closeEv (slotRecordId i r) inc.pair)) clk.val i r row init inc
        (Inc.appendOwn inc (es.map Ev.entry)))
    (matched : let es := rtoEntries inc r row.congestion clk
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es.map (closeEv (slotRecordId i r) inc.pair))
        (slotRecordId i r) row (Inc.appendOwn inc (es.map Ev.entry))) :
    SlotInv laws config key cookieKey deviceMtu cs' (l ++ (rtoEntries inc r row.congestion clk).map
      (closeEv (slotRecordId i r) inc.pair)) clk s'.reports_owed s'.advice_owed i row := by
  dsimp only at step matched
  let es := rtoEntries inc r row.congestion clk
  let after := Inc.appendOwn inc (es.map Ev.entry)
  have logged : after.proto = cwOpt (ectEver inc.proto) clk.val inc.proto := by
    change proj (entries (Inc.appendOwn inc ((rtoEntries inc r row.congestion clk).map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
    rfl
  obtain ⟨_, backoffRun⟩ := tick_rto_shape _ _ _ _ slot rfl branch run
  have four := backoffRun.four_tuple
  have deadline := backoffRun.effects.retry_deadline
  have keepAck := backoffRun.effects.ack_owed_preserved
  have next := backoffRun.effects.next_send
  have fields := backoffRun.effects.host
  have ready := backoffRun.effects.owes
  have handled := backoffRun.effects.ack_handled
  have kept := backoffRun.effects.preserved
  have state : row.state = r.state := kept .state (by decide)
  have una : row.send.una = r.send.una := kept .sendUna (by decide)
  have iss : row.send.iss = r.send.iss := kept .sendIss (by decide)
  have maxSent : row.send.max = r.send.max := kept .sendMax (by decide)
  have fin : row.send.fin = r.send.fin := kept .sendFin (by decide)
  have recvBuf : row.recv_buffer = r.recv_buffer := kept .recvBuffer (by decide)
  have sendBuf : row.send_buffer = r.send_buffer := kept .sendBuffer (by decide)
  have recvEdge : row.recv.edge = r.recv.edge := kept .recvEdge (by decide)
  have recvNext : row.recv.next = r.recv.next := kept .recvNext (by decide)
  have recvFin : row.recv.fin = r.recv.fin := kept .recvFin (by decide)
  have recvEarly : row.early = r.early := kept .recvEarly (by decide)
  have ends : row.ends = r.ends := kept .ends (by decide)
  have agreed : row.agreed = r.agreed := kept .agreed (by decide)
  have priorLast : (cs (slotRecordId i r)).getLast? = some inc := by rw [step.cs_nm]; simp
  have active : ActiveAt deviceMtu laws cs l i r inc :=
    ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, priorLast, step.match0⟩
  have recordId := TcpLayerTopFrameHost.recordId_eq step
  have last : (cs' (slotRecordId i row)).getLast? = some after := by
    rw [recordId, step.cs'_nm]
    simp [after, es]
  have current (c : Inc Msg) (a : ActiveAt deviceMtu laws cs' (l ++ es.map (closeEv (slotRecordId i r) inc.pair))
      i row c) : c = after := by
    have read := a.2.1
    rw [last] at read
    exact (Option.some.inj read).symm
  have currentMatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ es.map (closeEv (slotRecordId i r) inc.pair)) (slotRecordId i row) row after := by
    rw [recordId]
    exact matched
  have clockForward : r.now.val ≤ row.now.val := by rw [fields.clock_eq]; exact slot.row_now_le
  have owed : RowReadyOrDeferred row := Or.inl ready
  have retransmitArmed : row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val := by
    by_cases saturated : row.timers.retransmit = seq.FAR
    · right
      rw [saturated] at deadline
      have bounded : seq.FAR.val ≤ clk.val + row.rtt.rto.val := by
        rw [deadline]
        exact Nat.min_le_left _ _
      exact bounded.trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
    · exact Or.inl saturated
  obtain ⟨rtoFloor, persistFloor, persistWake⟩ :=
    backoff_timer_bounds slot active branch fields deadline next una (slot.slot_wf.connected four).una_le_next maxSent fin sendBuf
  obtain ⟨timeout, eligible, idleDeadlines⟩ := idle_bounds_backoff slot branch run
  have nextUna : row.send.next = row.send.una := by rw [next, una]; split <;> simp_all
  have probe : ProbeOwed row := fun past closed => by
    rw [una, iss] at past
    rw [show row.send.window = r.send.window from kept .sendWindow (by decide), fields.counted_expiry] at closed
    rw [sendBuf]
    by_cases shut : r.send.window = 0#u64
    · exact fields.probe_first past shut
    · refine absurd (closed.resolve_left shut) fun none_ => ?_
      have runs := lt_of_le_of_ne (le_far r.retrans.retry_since) fun same => counted past (UScalar.eq_of_val_eq same)
      rw [TcpLayerTopTimersTickRto.rtoExpiryCount_of_eligible r (by simpa [shut] using runs) fun zero => shut zero.2.1] at none_
      have := congrArg UScalar.val none_
      rw [core.num.U8.saturating_add_val_eq, UScalar.max_UScalarTy_U8_eq.trans U8.max_eq] at this
      change min 255 (_ + 1) = 0 at this
      omega
  have old := slot.resend_kept inc active
  have over : r.send_cold.ts_bytes_at.val < clk.val :=
    (old.stamps.over branch.outstanding fun far => branch.retransmit_due.2.ne (congrArg UScalar.val far)).trans_le
      branch.retransmit_due.1
  have stamps : row.send_cold.ts_bytes_at = r.send_cold.ts_bytes_at := (kept .sendColdTs (by decide)).2
  have clock : row.now = clk := fields.clock_eq
  refine {
    row_now_le := by rw [fields.clock_eq]
    row_ecn_hold_clock := EcnHoldClock.of_free backoffRun.effects.ecn.2.1
    row_fresh_isn := slot.row_fresh_isn.of_parts (congrArg conn.ReopenState.from_tw fields.reopen_eq)
      fields.isn_eq state maxSent iss (kept .ends (by decide)) fields.isn_chosen_at_eq (Nat.le_refl _)
    reports_owed_sound := ?_
    advice_owed_sound := ?_
    toRowClauses := slot.toRowClauses.frame [.coldMask, .coldTx, .coldRx, .reset, .closeReport,
        .r2Syn, .tsOffset, .offerTimestamps, .activeTsOffer]
      (by
        row_same <;> first
          | rw [recvBuf]
          | rw [sendBuf]
          | rw [recvEarly]
          | rw [agreed]
          | exact fields.next_rtt_eq)
      (by
        row_rest
        case coldMaskSound =>
          exact fields.cold_sound
        case liveNoReset =>
          simpa only [state, fields.reset_eq] using slot.live_no_reset
        case liveNoCloseReport =>
          simpa only [state, fields.close_report_eq] using slot.live_no_close_report
        case retransLimitsWf =>
          simpa only [fields.syn_limit_eq] using slot.retrans_limits_wf
        case tsOffsetSync =>
          exact slot.ts_offset_sync.frame (fun h => state ▸ h)
            (fun hmay => hmay.of_eq (by rw [agreed]) (fun hs => ⟨state ▸ hs, kept .offerTs (by decide)⟩))
            ends fields.ts_offset_eq)
    slot_wf := slot_wf_backoff slot branch run last currentMatch
    reopen_saved_sync := ?_
    rto_floor := fun _ _ => rtoFloor
    persist_floor := fun _ _ => persistFloor
    persist_at_una := fun _ _ => persistWake
    time_wait_exact := ?_
    time_wait_only := ?_
    user_timeout_valid := timeout
    idle_positive_and_eligible := eligible
    idle_deadlines_exact := idleDeadlines
    rtt_min_floor := by simpa only [fields.rtt_config_eq] using slot.rtt_min_floor
    timers_wake_eq := fields.wake_eq
    owed_conn_replies := fun _ _ _ => Or.inl owed
    active_open_syn_due := fun _ _ _ _ => Or.inl owed
    ack_deadline_armed := ?_
    unacked_rto_armed := fun _ _ _ _ =>
      ⟨by rw [una, maxSent]; exact branch.outstanding, Or.inr (retransmitArmed.imp id Or.inl)⟩
    unacked_retransmit_armed := fun _ _ _ => retransmitArmed.imp id (fun b => Or.inl (Or.inl b))
    window_waits := fun c activeAfter => by
      obtain rfl := current c activeAfter
      exact .of_flight currentMatch (state ▸ four) ((slot_wf_backoff slot branch run last currentMatch).connected (state ▸ four))
        (by rw [una, maxSent]; exact branch.outstanding) fun opens =>
          have opens := state.symm.trans opens
          fields.persist_eq.elim id fun moved =>
            (moved.resolve_left fun now_ => now_.2 ((slot.syn_una_iss_sync four).1 (.inl opens))).trans
              ((slot.window_waits inc active).opening opens)
    fin_queued_progress := fun _ _ _ => Or.inl owed
    fin_queued_ready := fun _ _ _ _ _ _ => .inl owed
    text_kept := fun _ _ => .of_ready owed
    resend_kept := fun _ _ => .of_ready owed
      (.inr ⟨nextUna, by rw [una, maxSent]; exact branch.outstanding, by rw [fields.rxt_una, una],
        by rw [stamps, clock]; exact over, probe⟩)
      ⟨fun _ => by rw [stamps, clock]; exact over.le, fun _ runs => by
        have := fields.rto_lower
        have : row.timers.retransmit.val ≠ seq.FAR.val := fun far => runs (UScalar.eq_of_val_eq far)
        rw [stamps]
        omega⟩
    unsent_progress := fun _ _ _ _ _ _ => Or.inl owed
    pending_reset_tracked := fun _ => ready
    pending_report_pullable := fun c activeAfter pending => by
      obtain rfl := current c activeAfter
      exact (pending currentMatch.no_pending_obl).elim }
  · intro quiet
    rw [reports] at quiet
    exact (Bool.or_eq_false_iff.mp quiet).1
  · intro quiet
    rw [advice] at quiet
    exact (Bool.or_eq_false_iff.mp quiet).1
  · intro c activeAfter reopened
    obtain rfl := current c activeAfter
    rw [fields.reopen_eq] at reopened
    obtain ⟨syn, started, bodySeat⟩ := slot.reopen_saved_sync inc active reopened
    exact ⟨state.trans syn, (kept .opened (by decide)).trans started,
      TcpLayerTopInv.ReopenSeatIss.frame bodySeat iss (by rw [fields.reopen_eq])
        (fun hd => ⟨fields.isn_eq.trans hd, maxSent⟩)⟩
  · intro c activeAfter waiting
    exfalso
    have flat := matched.tw_una_max waiting
    rw [una, maxSent] at flat
    have outstanding := branch.outstanding
    rw [flat] at outstanding
    exact Nat.lt_irrefl _ outstanding
  · have owner : row.orphaned = r.orphaned := kept .orphaned (by decide)
    simpa only [ClosingTimerInactive, state, owner, fields.time_wait_eq,
      (backoff_kept slot branch run).2] using slot.time_wait_only
  · intro c idx rx activeAfter
    obtain rfl := current c activeAfter
    exact ack_deadline_backoff slot active _ logged rfl state ready keepAck handled idx rx

end

#print axioms slot_wf_backoff
#print axioms slot_inv_backoff
end TcpLayerTopTimersTickRtoOk
