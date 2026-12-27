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
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.IdleRestart.PlanOpenZeroOfEmpty
import TcpLayer.Lemmas.Timers.IdleRestart.RestartAfterIdleFullFrame
import TcpLayer.Lemmas.Timers.IdleRestart.RowMatchesIncAfterIdleRestart
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Late.AnsweredKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersIdleRestart

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame

section ReceiptAndPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem slotInv_after_idleRestart
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row restarted : conn.Conn Bf Rn}
    {pre : List (Inc Msg)} {inc inc' : Inc Msg} {cv : CongestionVars}
    (hold : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) (noTw : row.state ≠ .TimeWait)
    (noSs : row.state ≠ .SynSent) (noSr : row.state ≠ .SynReceived)
    (hcs : cs (slotRecordId i row) = pre ++ [inc])
    (hcs' : cs' = TcpLayerTopTimersTickReads.csAppend cs (slotRecordId i row) pre inc
      [Ev.entry (.idleRestart clk.val cv)])
    (hinc' : inc' = Inc.appendOwn inc [Ev.entry (.idleRestart clk.val cv)])
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok (true, restarted))
    (_hcv : cv = ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩)
    (hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i row) inc.pair (.idleRestart clk.val cv)])
      (slotRecordId i row) restarted inc')
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
      inc'.start.isReopened (inc'.own.any Ev.isRebuilt)) :
    SlotInv laws config key cookieKey deviceMtu cs'
      (l ++ [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i row) inc.pair (.idleRestart clk.val cv)])
      clk ro ao i restarted := by
  have hm_bound := ((hold.connected four).congestion_wf).1
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted clk hm_bound hrun
  set nm := slotRecordId i row
  set esIdle := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair (.idleRestart clk.val cv)]
  have hid_eq : slotRecordId i restarted = nm := by dsimp only [nm]; unfold slotRecordId; rw [hframe.generation]
  have hgetLast : (cs' nm).getLast? = some inc' := by
    have hcsnm : cs' nm = pre ++ [inc'] := by
      rw [hcs', hinc']
      simp [TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany,
        TcpLayerTopFrame.Inc.appendOwn]
    rw [hcsnm, List.getLast?_concat]
  have hback : ∀ inc0, ActiveAt deviceMtu laws cs' (l ++ esIdle) i restarted inc0 →
      inc0 = inc' ∧ ActiveAt deviceMtu laws cs l i row inc := by
    intro inc0 ⟨hlive0, hlast0, hrm0⟩
    rw [hid_eq, hgetLast] at hlast0
    obtain rfl := Option.some.inj hlast0
    have hlive : row.state ≠ .Closed := fun hc => by rw [hc] at four; exact absurd four (by simp [HasFourTuple])
    have hlast : (cs nm).getLast? = some inc := by rw [hcs]; simp
    have hft := hold.slot_wf.connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, inc_old, hlast_old, hrm_old, _⟩ := hft four
    rw [hlast] at hlast_old
    obtain rfl := Option.some.inj hlast_old
    exact ⟨rfl, hlive, hlast, hrm_old⟩
  have hlog' : entries inc'.log = entries inc.log ++ [.idleRestart clk.val cv] := by
    rw [hinc', appendOwn_entries]; simp [entries]
  have hproto' : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl]
    rw [show entries inc'.log = entries inc.log ++ [.idleRestart clk.val cv] from hlog']
    simp [proj, List.filterMap_append, Entry.event?]
  have hagr' : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hcong_wf : CongestionWf restarted.congestion restarted.cc.cubic := by
    have hwf := (hold.connected four).congestion_wf
    exact ⟨by rw [hframe.mss]; exact hwf.1,
      by rw [hframe.recover]; exact hwf.2.1,
      by rw [hframe.recover]; exact hwf.2.2⟩
  refine
    { row_now_le := by rw [hframe.now]; exact hold.row_now_le
      row_ecn_hold_clock := hold.row_ecn_hold_clock.of_frame (by rw [hframe.state])
        (fun h => by rw [hframe.ecn] at h; exact h) (by rw [hframe.timers]) le_rfl
        (fun _ => by rw [hframe.ecn]) (Nat.le_of_eq (congrArg UScalar.val hframe.now.symm))
      row_fresh_isn := by
        rw [hframe.eq]
        exact hold.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (Nat.le_refl _)
      reports_owed_sound := fun h0 => by rw [hframe.reports]; exact hold.reports_owed_sound h0
      advice_owed_sound := fun h0 => by rw [hframe.retrans]; exact hold.advice_owed_sound h0
      toRowClauses := hold.toRowClauses.frame [.coldTx, .coldRx]
        (by
          row_same <;> first
            | rw [hframe.state]
            | rw [hframe.reset]
            | rw [hframe.reports]
            | rw [hframe.send]
            | rw [hframe.recv]
            | rw [hframe.recv_buffer]
            | rw [hframe.retrans]
            | rw [hframe.ends]
            | rw [hframe.send_cold]
            | rw [hframe.agreed]
            | rw [hframe.early]
            | rw [hframe.send_buffer]
            | rw [hframe.settings]
            | rw [hframe.cold_mask]
            | rw [hframe.eq])
        (by
          row_rest
          case coldMaskSound =>
            obtain ⟨c1, c2⟩ := hold.cold_mask_sound
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rw [hframe.cold_mask]; apply c1
              simpa only [coldTx, hframe.cold_mask, hframe.tos, hframe.hop_limit, hframe.state,
                hframe.ecn, hframe.agreed, hframe.recovery, hframe.send, hframe.early,
                hframe.settings, hframe.send_cold] using h
            · rw [hframe.cold_mask]; apply c2
              simpa only [coldRx, hframe.cold_mask, hframe.send_cold, hframe.recovery, hframe.sacked,
                hframe.reopen, hframe.retrans, hframe.ecn, hframe.agreed, hframe.settings,
                hframe.recv_cold] using h)
      slot_wf := by
        have w1 := hold.slot_wf.recv_ring
        have w2 := hold.slot_wf.send_ring
        have w3 := hold.slot_wf.recv_storage
        have w4 := hold.slot_wf.send_storage
        have w5 := hold.slot_wf.early_rows
        have w6 := hold.slot_wf.sacked_rows
        have w7 := hold.slot_wf.sack_board
        have w8 := hold.slot_wf.early_runs
        have w9 := hold.slot_wf.ack_delay_le
        have w10 := hold.slot_wf.challenge_le
        have w11 := hold.slot_wf.keep_alive_ms_ok
        have w12 := hold.slot_wf.user_timeout_ms_ok
        have w12a := hold.slot_wf.keep_alive_intvl_ms_ok
        have w12b := hold.slot_wf.keep_alive_probes_ok
        have w13 := hold.slot_wf.idle_off_iff
        have w14 := hold.slot_wf.closed
        have w15 := hold.slot_wf.listener
        have w16 := hold.slot_wf.connected
        refine ⟨by rw [hframe.recv_buffer]; exact w1,
          by rw [hframe.send_buffer]; exact w2,
          by rw [hframe.recv_buffer]; exact w3,
          by rw [hframe.send_buffer]; exact w4,
          by rw [hframe.early]; exact w5,
          by rw [hframe.sacked]; exact w6,
          ?_,
          by rw [hframe.early, hframe.recv, hframe.recv_buffer]; exact w8,
          by rw [hframe.ack_delay_ms]; exact w9,
          by rw [hframe.challenge, hframe.settings]; exact w10,
          by rw [hframe.keep_alive_ms]; exact w11,
          by rw [hframe.user_timeout_ms]; exact w12,
          by rw [hframe.settings]; exact w12a,
          by rw [hframe.settings]; exact w12b,
          by rw [hframe.idle, hframe.keep_alive_ms, hframe.user_timeout_ms]; exact w13,
          fun hc => by rw [hframe.state] at hc; exact (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four hc).elim,
          fun hl => by rw [hframe.state] at hl; exact (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four hl).elim,
          fun hft => ?_, by rw [hframe.eq]; exact hold.slot_wf.flight,
          by rw [hframe.eq]; exact hold.slot_wf.initial_none,
          by rw [hframe.eq]; exact hold.slot_wf.unconnected_empty,
          by rw [hframe.eq]; exact hold.slot_wf.deferred_first⟩
        · simpa only [TcpLayerSackInv.SackBoardInv, hframe.sacked, hframe.send] using w7
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
            a17, a18, a19, a20, a21, a22, a23, a24, a25, _, a27, a28, a29,
            _, _, _, gen⟩ := w16 (by rw [← hframe.state]; exact hft)
          refine ⟨by rw [hframe.send]; exact a1, by rw [hframe.send]; exact a2,
            by rw [hframe.send]; exact a3, by rw [hframe.send]; exact a4,
            by rw [hframe.send]; exact a5,
            slotSpan_of_eqs a6 hframe.send (by rw [hframe.eq]) (by rw [hframe.eq]),
            by rw [hframe.send]; exact a7, by rw [hframe.send]; exact a8,
            by rw [hframe.agreed]; exact a9, by rw [hframe.agreed]; exact a10,
            by rw [hframe.recv]; exact a11, by rw [hframe.recv]; exact a12,
            by rw [hframe.recv]; exact a13, by rw [hframe.recv]; exact a14,
            by rw [hframe.recv, hframe.agreed]; exact a15, by rw [hframe.recv]; exact a16,
            by rw [hframe.rtt_config]; exact a17, by rw [hframe.rtt]; exact a18,
            by rw [hframe.rtt]; exact a19, by rw [hframe.rtt]; exact a20,
            by rw [hframe.keep_alive_from, hframe.now]; exact a21,
            by rw [hframe.retrans, hframe.now]; exact a22,
            by rw [hframe.retry_since, hframe.now]; exact a23,
            by rw [hframe.last_heard, hframe.now]; exact a24,
            by simpa only [TxChecksumAndMtuOk, hframe.agreed, hframe.ends, hframe.send_cold,
              hframe.tx_base_sum, hframe.tx_max_len] using a25,
            hcong_wf,
            by simpa only [textStart, hframe.send, hframe.send_buffer] using a27,
            by rw [hframe.recv, hframe.recv_buffer]; exact a28,
            by rw [hframe.retrans, hframe.now]; exact a29,
            inc', by rw [hid_eq]; exact hgetLast, by rw [hid_eq]; exact hrm',
            by rw [hframe.generation]; exact gen⟩
      reopen_saved_sync := fun inc0 ha htw => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        obtain ⟨hst, _⟩ := hold.reopen_saved_sync inc ha_old (by rw [← hframe.reopen]; exact htw)
        exact (noSr hst).elim
      rto_floor := fun inc0 ha hf => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [rtoFloorOf, hframe.timers, hframe.now, hframe.rtt, hframe.ecn] using
          hold.rto_floor inc ha_old (by rw [← hframe.timers]; exact hf)
      persist_floor := fun inc0 ha hf => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [hframe.timers, hframe.now] using
          hold.persist_floor inc ha_old (by rw [← hframe.timers]; exact hf)
      persist_at_una := fun inc0 ha => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        exact (hold.persist_at_una inc ha_old).of_frame (by rw [hframe.timers]) hframe.send (by rw [hframe.send_buffer])
      time_wait_exact := fun inc0 ha htw => by
        rw [hframe.state] at htw
        exact (noTw htw).elim
      time_wait_only := fun hntw => by
        have htw_far : restarted.incarnation.tw_at_far = row.incarnation.tw_at_far := hframe.tw_at_far
        rw [hframe.timers, htw_far]
        have owner : restarted.orphaned = row.orphaned := by rw [hframe.eq]
        exact hold.time_wait_only (by simpa only [ClosingTimerInactive, hframe.state, owner] using hntw)
      user_timeout_valid := fun hne => by
        have hund : TcpEffect.undelivered restarted = TcpEffect.undelivered row := by
          have hsd : restarted.incarnation.send = row.incarnation.send := hframe.send
          have hrt0 : restarted.incarnation.retrans = row.incarnation.retrans := hframe.retrans
          unfold TcpEffect.undelivered
          rw [hsd, hrt0]
        rw [hframe.user_timeout_ms, hframe.state, hund, hframe.keep_alive_ms, hframe.probes_unanswered]
        exact hold.user_timeout_valid (by rw [← hframe.user_timeout_at]; exact hne)
      idle_positive_and_eligible := fun hne => by
        obtain ⟨h1, t_arm, h2, h3⟩ :=
          hold.idle_positive_and_eligible (by rw [← hframe.timers]; exact hne)
        refine ⟨?_, t_arm, by rw [hframe.now]; exact h2, by rw [hframe.timers]; exact h3⟩
        have hund : TcpEffect.undelivered restarted = TcpEffect.undelivered row := by
          have hsd : restarted.incarnation.send = row.incarnation.send := hframe.send
          have hrt0 : restarted.incarnation.retrans = row.incarnation.retrans := hframe.retrans
          unfold TcpEffect.undelivered
          rw [hsd, hrt0]
        simpa only [IdleEligibleOrUserTimeoutActive, hframe.state, hframe.idle, hframe.keep_alive_at,
          hframe.keep_alive_owed, hframe.user_timeout_at, hframe.probe_answered, hframe.keep_alive_ms,
          hframe.user_timeout_ms, hframe.send, hframe.probes_unanswered, hund] using h1
      idle_deadlines_exact := by
        have hopened : restarted.incarnation.opened = row.incarnation.opened := by rw [hframe.eq]
        have left : TcpEffect.resendLeft restarted = TcpEffect.resendLeft row :=
          TcpEffect.resendLeft_congr (by rw [hframe.eq]) (by rw [hframe.eq]) (by rw [hframe.eq])
        have wait : TcpEffect.resendUntil restarted = TcpEffect.resendUntil row :=
          TcpEffect.resendUntil_congr (by rw [hframe.eq]) (by rw [hframe.eq])
        have hund : TcpEffect.undelivered restarted = TcpEffect.undelivered row := by
          have hsd : restarted.incarnation.send = row.incarnation.send := hframe.send
          have hrt0 : restarted.incarnation.retrans = row.incarnation.retrans := hframe.retrans
          unfold TcpEffect.undelivered
          rw [hsd, hrt0]
        have timeoutClock : restarted.incarnation.idle_timeout_from = row.incarnation.idle_timeout_from := by
          rw [hframe.eq]
        simpa only [left, wait, hund, TcpEffect.undeliveredSince_congr hframe.send hframe.retrans, hframe.timers, hframe.state, hframe.rtt, hframe.probe_answered, hframe.settings,
          hframe.keep_alive_at, hframe.user_timeout_at, hframe.keep_alive_ms, hframe.user_timeout_ms,
          hframe.keep_alive_owed, hframe.idle, keepAliveDeadline, userTimeoutDeadline, KaOwedDue,
          RowReadyOrDeferred, hframe.owes, hframe.cold_mask,
          TcpEffect.halfOpenPassive, TcpEffect.inSynReceived, TcpLayerReturnsToListen.returnsToListen,
          TcpLayerReturnsToListen.openedPassive, TcpLayerReturnsToListen.noFin, hopened,
          hframe.keep_alive_from, hframe.last_keep_alive, hframe.retry_since, hframe.last_heard, timeoutClock, hframe.send,
          hframe.retrans, hframe.probes_unanswered, hframe.now] using hold.idle_deadlines_exact
      rtt_min_floor := by rw [hframe.rtt_config]; exact hold.rtt_min_floor
      timers_wake_eq := by rw [hframe.timers]; exact hold.timers_wake_eq
      owed_conn_replies := fun inc0 ha hne => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hagr', hproto'] at hne
        rcases hold.owed_conn_replies inc ha_old hne with ready | held
        · exact Or.inl (by
            simpa only [RowReadyOrDeferred, hframe.owes, hframe.cold_mask] using ready)
        · exact Or.inr (held.frame (Nat.le_refl _) (by rw [hagr', hproto']) hframe.state
            hframe.send (congrArg (·.first_syn_ack) hframe.send_cold) hframe.ack_owed
            hframe.probe_answered hframe.retrans (congrArg (·.r2_ms) hframe.settings)
            (congrArg (·.retransmit) hframe.timers) (congrArg (·.rto) hframe.rtt)
            (fun held => (congrArg (·.timer_hold) hframe.ecn).trans held))
      active_open_syn_due := fun inc0 ha hss => by
        rw [hframe.state] at hss; exact (noSs hss).elim
      ack_deadline_armed := fun inc0 idx rx ha hget hneed hnoack => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hproto'] at hget
        rw [hagr', hproto'] at hneed hnoack
        obtain ⟨h1, h2, h3, h4⟩ := hold.ack_deadline_armed inc idx rx ha_old hget hneed
          (fun k tx hk htx => hnoack k tx hk htx)
        refine ⟨by rw [hframe.state]; exact h1, by rw [hframe.state]; exact h2,
          by rw [hframe.state]; exact h3, ?_⟩
        rcases h4 with h4a | ⟨ha1, ha2, h4b | h4c⟩ | h4d
        · exact Or.inl (by simpa only [hframe.ack_owed, hframe.owes] using h4a)
        · exact Or.inr (Or.inl ⟨by rw [hframe.ack_owed]; exact ha1,
            by rw [hframe.cold_mask]; exact ha2,
            Or.inl (by rw [hid_eq]; exact TcpLayerTopRecoverable.ackDeferredBelow_append_right h4b)⟩)
        · exact Or.inr (Or.inl ⟨by rw [hframe.ack_owed]; exact ha1,
            by rw [hframe.cold_mask]; exact ha2, Or.inr h4c⟩)
        · exact Or.inr (Or.inr (by simpa only [hframe.timers] using h4d))
      unacked_rto_armed := fun inc0 t0 ha heo => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hagr', hproto'] at heo
        simpa only [hframe.send, RowReadyOrDeferred, hframe.owes, hframe.cold_mask, hframe.timers,
          hframe.rtt, RtoProgressClock, hframe.ecn] using hold.unacked_rto_armed inc t0 ha_old heo
      unacked_retransmit_armed := fun inc0 ha hlt => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [hframe.send, hframe.timers, hframe.rtt, RtoProgressClock, hframe.ecn,
          RowReadyOrDeferred, hframe.owes, hframe.cold_mask, hframe.state] using
          hold.unacked_retransmit_armed inc ha_old (by rw [← hframe.send]; exact hlt)
      zwp_armed := fun inc0 b ha hpaw hlen => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hagr', hproto'] at hpaw
        simpa only [hframe.send, hframe.send_buffer, RowReadyOrDeferred, hframe.owes,
          hframe.cold_mask, hframe.timers, hframe.rtt, RtoProgressClock, hframe.ecn] using
          hold.zwp_armed inc b ha_old hpaw (by rw [← hframe.send_buffer]; exact hlen)
      window_waits := fun inc0 ha => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hlog', hagr', hframe.eq]
        exact ((hold.window_waits inc ha_old).at_slot hold.slot_wf hold.row_now_le ha_old.1 ha_old.2.2
          (es := [.idleRestart clk.val cv]) (by simp [WaitQuiet]) (by simp [Entry.time])).of_frame id
      fin_queued_progress := fun inc0 ha hfin => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [RowReadyOrDeferred, TcpLayerTopInv.QueuedOutputTimer,
          TcpLayerTopInv.QueuedTimerArmed, hframe.owes, hframe.cold_mask, hframe.send,
          hframe.timers, hframe.rtt, hframe.ecn] using
          hold.fin_queued_progress inc ha_old (by rw [← hframe.send]; exact hfin)
      fin_queued_ready := fun inc0 ha hfin huna hlen hfree => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [hframe.send, RowReadyOrDeferred, hframe.owes, hframe.cold_mask] using
          hold.fin_queued_ready inc ha_old (by rw [← hframe.send]; exact hfin)
            (by rw [← hframe.send]; exact huna) (by rw [← hframe.send_buffer]; exact hlen)
            (by rw [hframe.eq] at hfree; exact hfree)
      text_kept := fun inc0 ha => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hframe.eq]
        exact (hold.text_kept inc ha_old).of_frame id
      resend_kept := fun inc0 ha => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        rw [hframe.eq]
        exact (hold.resend_kept inc ha_old).of_frame id
          (answered := TcpLayerLetGo.answered_kept hlog' (by simp) (by rw [hagr', hproto']; exact fun _ => id))
      unsent_progress := fun inc0 ha hft hns hlen huna => by
        obtain ⟨rfl, ha_old⟩ := hback inc0 ha
        simpa only [RowReadyOrDeferred, TcpLayerTopInv.QueuedOutputTimer,
          TcpLayerTopInv.QueuedTimerArmed, hframe.owes, hframe.cold_mask, hframe.timers,
          hframe.rtt, hframe.ecn] using hold.unsent_progress inc ha_old
            (by rw [← hframe.state]; exact hft) (by rw [← hframe.state]; exact hns)
            (by rw [← hframe.send_buffer]; exact hlen) (by rw [← hframe.send]; exact huna)
      pending_reset_tracked := fun hnr => by
        rw [hframe.owes]; exact hold.pending_reset_tracked (by rw [← hframe.reset]; exact hnr)
      pending_report_pullable := fun inc0 ha hneg => by
        obtain ⟨rfl, _⟩ := hback inc0 ha
        exact (hneg hno').elim }

theorem idleRestart_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {plan : output.Plan} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s i row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (hclk : s.clock = TcpLayerStepClock.effNow s now)
    (hplan : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (hpos : plan.text > 0#u64)
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerStepClock.effNow s now) =
        ok (true, restarted))
    (hcnt : TcpLayerTopRowReads.ClosingNoText row)
    (hsendLe : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopRowRecovery.LastSendLe row inc) :
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ esIdle cs',
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ esIdle) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ esIdle) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ esIdle) ∧
      MadeAt r (TcpLayerStepClock.effNow s now).val esIdle ∧
      OnTime r l esIdle (TcpLayerStepClock.effNow s now).val
        (TcpLayerStepClock.effNow s now).val ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        ∃ cv, cs' (slotRecordId i row) = (cs (slotRecordId i row)).dropLast ++
          [Inc.appendOwn inc [Ev.entry (.idleRestart s.clock.val cv)]] ∧
          cv = ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val, restarted.congestion.mss.val⟩) := by
  dsimp only
  obtain ⟨four, noTw, noSs, noSr⟩ := plan_text_pos_open_state
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row plan hplan hpos
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot
  have hft := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw_bnd, _, _, _,
    inc, hlast, hrm, _⟩ := hft four
  have mssBound : row.congestion.mss.val ≤ 65535 := hcw_bnd.1
  have hrun_clk : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock = ok (true, restarted) := by
    rw [hclk]; exact hrun
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted s.clock mssBound hrun_clk
  let nm := slotRecordId i row
  let cv : CongestionVars := ⟨restarted.congestion.cwnd.val, restarted.congestion.ssthresh.val,
    restarted.congestion.mss.val⟩
  let eIdle : Entry Msg := .idleRestart s.clock.val cv
  let esIdle : List (CallsEv Msg) := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle]
  let xsIdle : List (Tagged Msg) := [eIdle].map (TcpLayerTopTimersTickReads.tickTag inc.pair)
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
  let pre := (cs nm).dropLast
  have hcs_eq : cs nm = pre ++ [inc] := by
    have hne : cs nm ≠ [] := fun h0 => by rw [h0] at hlast; simp at hlast
    have hdl := List.dropLast_append_getLast hne
    have hget_last : (cs nm).getLast hne = inc := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    simpa only [pre, hget_last] using hdl.symm
  let cs' := TcpLayerTopTimersTickReads.csAppend cs nm pre inc [Ev.entry eIdle]
  let inc' := Inc.appendOwn inc [Ev.entry eIdle]
  have hest := established_of_open_state hold hrm hplan hpos four noTw noSs noSr hcnt
  obtain ⟨⟨pc, hpc, hpc_cw, hpc_ss, hpc_mss⟩, _⟩ := hrm.cong_sync four hest
  have hgap := restart_after_idle_gap
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted s.clock mssBound hrun_clk
  have hrto : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
      (row.incarnation.rtt.rto.val : Rat) := (hrm.rto_sync four).1
  have hstep : IdleRestartStepOk tcpEndpointConfig.rto inc.agreed (entries inc.log) s.clock.val cv := by
    refine ⟨pc, hpc, ?_, ?_, ?_, ?_⟩
    · have hlt : cv.cwnd < pc.cwnd := by rw [hpc_cw]; exact hframe.cwnd_lt
      have hiw : cv.cwnd = initialWindow pc.smss := by rw [hpc_mss]; exact hframe.cwnd_iw
      omega
    · rw [hpc_ss]; exact congrArg UScalar.val hframe.ssthresh
    · rw [hpc_mss]; exact congrArg UScalar.val hframe.mss
    · intro t0 ht0
      have hle0 : t0 ≤ row.incarnation.last_send.val := hsendLe inc hlast four t0 ht0
      have hq0 : (t0 : Rat) ≤ (row.incarnation.last_send.val : Rat) := by exact_mod_cast hle0
      have hq1 : ((row.incarnation.last_send.val + row.incarnation.rtt.rto.val : Nat) : Rat) <
          (s.clock.val : Rat) := by exact_mod_cast hgap
      push_cast at hq1
      linarith
  obtain ⟨hR', hno', hproto'⟩ := hostReads_append_idleRestart cv hR hrm.in_names hcs_eq
    hRel.clock_inv.host_time_le hRows.handOffs_complete hrm.not_ended hstep hrm.no_pending_obl
  have hno_raw : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [eIdle]) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
    have hent : entries (Inc.appendOwn inc [Ev.entry eIdle]).log = entries inc.log ++ [eIdle] := by
      rw [appendOwn_entries]; simp [entries]
    change NoPendingEndpointObligations tcpEndpointConfig (Inc.appendOwn inc [Ev.entry eIdle]).agreed
      (entries inc.log ++ [eIdle]) (Inc.appendOwn inc [Ev.entry eIdle]).start.isReopened
      (inc.own.any Ev.isRebuilt)
    rw [← hent]
    exact_flag hno'
  have hrm' := rowMatchesInc_after_idleRestart hRows hslot hrm four noTw noSs noSr mssBound hrun_clk hno_raw
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 s.rows i row back hmut restarted
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' i restarted :=
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
      key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
      count := sameCount,
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some restarted)) j = _
        rw [readBack]; simp only [hj, ↓reduceIte]
      at_row := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some restarted)) i = _
        rw [readBack]; simp }
  have hSlotInv' := slotInv_after_idleRestart hold four noTw noSs noSr hcs_eq rfl rfl hrun_clk rfl hrm' hno'
  have hlive : row.state ≠ .Closed := fun hc => by rw [hc] at four; exact absurd four (by simp [HasFourTuple])
  have hcs_ne' : ∀ n, n ≠ nm → cs' n = cs n := fun n hn => by
    simp only [cs', TcpLayerTopTimersTickReads.csAppend, hn, ↓reduceIte]
  have hcs_nm' : cs' nm = pre ++ [inc'] := by
    simp [cs', TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany,
      inc', TcpLayerTopFrame.Inc.appendOwn]
  have hnsd' : ∀ y m, (inc'.start = .reopened ∧
      inc'.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro y m ⟨h1, h2⟩
    have hcar : inc'.carried = inc.carried := rfl
    rw [hcar] at h2
    exact hRows.reopen_no_syn_data nm hrm.in_names inc (List.mem_of_getLast? hlast) y m ⟨h1, h2⟩
  have hlsc' : TcpProtoSpec.nextStart inc'.toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix inc'.agreed inc'.log)) = [] := by
    intro hns
    have hend_f : ended inc'.toConn.proto = false := by
      rw [hproto']; exact hrm.not_ended
    have h1 := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen inc'.toConn hns
    rw [hend_f] at h1; cases h1
  have hasw' : TcpProtoSpec.crossingSyns inc'.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    intro hcsy
    rw [hproto'] at hcsy ⊢
    exact hRows.all_syns_ws nm hrm.in_names inc (List.mem_of_getLast? hlast) hcsy
  obtain ⟨hRel', cs'', hR'', hRows', hnb', hdue', hcs_ne, hsFit⟩ :=
    TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (quiet := fun e he => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at he; rw [he]; rfl)
      (receiveQuiet := fun e he => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at he; rw [he]; rfl)
      (stillReopen := fun _ => hframe.reopen)
      (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff (by
        intro _ member
        have same := List.mem_singleton.mp member
        dsimp only [eIdle] at same
        cases same))
      (hdtw := fun _ h _ _ _ => by rw [hframe.eq]; exact h.frame rfl rfl rfl) hRel hslot hup id id
      hframe.generation hframe.ends hframe.bound (Or.inl hframe.reset) hlive (Or.inl hframe.state)
      (fun _ hd => ⟨hlive, by simpa only [hframe.cold_mask] using hd⟩)
      (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair [eIdle])
      (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged (fun e he => by
        obtain rfl := List.mem_singleton.mp he; rfl))
      (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; obtain rfl := List.mem_singleton.mp he; rfl)
      (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; obtain rfl := List.mem_singleton.mp he; rfl)
      (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept (fun e he => by obtain rfl := List.mem_singleton.mp he; exact ⟨rfl, rfl, rfl, rfl⟩))
      (fun e he => by obtain rfl := List.mem_singleton.mp he; rfl)
      (fun _ st e he => by obtain rfl := List.mem_singleton.mp he; rfl)
      (fun prs hprs hnd hmem => ⟨prs, by
        unfold pendingReports at hprs ⊢
        rw [pendingReportsFrom_append, hprs, Option.bind_some]
        rfl, hnd, fun n r => by
        have hp_eq : rowPendingReports restarted = rowPendingReports row := by
          simp [rowPendingReports, hframe.reports, hframe.reset, hframe.owes, hframe.state]
        rw [hp_eq]
        constructor
        · intro hp
          by_cases hn : n = nm
          · subst hn; exact Or.inr ⟨rfl, (hmem r).mp hp⟩
          · exact Or.inl ⟨hp, hn⟩
        · rintro (⟨hp, _⟩ | ⟨hne, hr⟩)
          · exact hp
          · subst hne; exact (hmem r).mpr hr⟩)
      (by
        have hpend_old := hRel.host_queue.pending_reports_match
        obtain ⟨prs, hprs, hnd, hp2, _⟩ := hpend_old
        have hpend_row := hp2 i row hslot
        simpa [rowPendingReports, hframe.reports, hframe.reset, hframe.owes, hframe.state] using hpend_row)
      hR hRows hnb hdue
      (recordsFit := fun cs0 =>
        (∀ n, n ≠ nm → cs0 n = cs n) ∧
        cs0 nm = pre ++ [inc'])
      (fun _ => ⟨cs', inc', hR', hcs_ne', ⟨pre, inc, hcs_eq, hcs_nm', rfl, rfl, rfl, rfl⟩, hnsd', hlsc', hasw', hSlotInv',
        fun hcl => by rw [hframe.state] at hcl; exact (hlive hcl).elim,
        fun _ => hrm',
        ⟨hcs_ne', hcs_nm'⟩⟩)
  have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (TcpLayerStepClock.effNow s now).val esIdle := by
    intro ev hev ta hta
    obtain rfl := List.mem_singleton.mp hev
    change some s.clock.val = some ta at hta
    rw [← hclk]
    exact Option.some.inj hta.symm
  have hSlot2 : SlotSome mem s' i restarted := (TcpLayerTopTimersTickFrame.slot_cases hup hslot i restarted).2 (Or.inl ⟨rfl, rfl⟩)
  have hid_eq : slotRecordId i restarted = nm := by dsimp only [nm]; unfold slotRecordId; rw [hframe.generation]
  have hlive' : restarted.state ≠ .Closed := fun hc => by rw [hframe.state] at hc; exact hlive hc
  have hrm'' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ esIdle) nm restarted inc' := hrm'
  have hOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l esIdle
      (TcpLayerStepClock.effNow s now).val (TcpLayerStepClock.effNow s now).val := by
    rw [← hclk]
    refine TcpLayerTopCloseHelpers.onTime_of_close_abort_step
      (sized := sized_of_quiet (fun e he => by (try dsimp only [esIdle] at he); simp only [List.map_cons, List.map_nil, List.mem_singleton] at he; rw [he]; rfl))
      (quiet := fun e he => by (try dsimp only [esIdle] at he); simp only [List.map_cons, List.map_nil, List.mem_singleton] at he; rw [he]; rfl)
      hRel.clock_inv hR hRows hRel'.clock_inv hRel'.host_queue hR'' hRows'
      (le_refl _) (le_refl _) ⟨hslot, hlive, hlast, hrm⟩
      hcs_eq hsFit.2 hcs_ne ?_ rfl ?_ ?_ ?_
    · intro n hn
      dsimp only [esIdle] at hn
      rw [toHostLog_append,
        show [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair eIdle] =
          [eIdle].map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) from rfl,
        TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs,
        TcpLayerTopRecoverable.names_append, List.mem_append] at hn
      rcases hn with h1 | h2
      · exact h1
      · have hnm_eq := TcpLayerTopTimersTickFrameLog.names_conns h2
        subst hnm_eq
        exact hrm.in_names
    · intro j r' c ⟨hj_slot, hj_live, hj_last, hj_rm⟩
      by_cases hj : j = i
      · subst hj
        have hr_eq : r' = restarted := by
          obtain ⟨_, _, _, hr1⟩ := hj_slot
          obtain ⟨_, _, _, hr2⟩ := hSlot2
          exact Option.some.inj (ok_inj (hr1.symm.trans hr2))
        subst hr_eq
        rw [hid_eq, hsFit.2] at hj_last
        rw [List.getLast?_concat] at hj_last
        obtain rfl := Option.some.inj hj_last
        exact Or.inl ⟨rfl, rfl, ⟨[], by rw [show inc'.proto = inc.proto from hproto']; simp, by simp⟩, hid_eq⟩
      · have hne_id : slotRecordId j r' ≠ nm := fun heq => hj (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
        have hslot0 : SlotSome mem s j r' := by
          rcases (TcpLayerTopTimersTickFrame.slot_cases hup hslot j r').1 hj_slot with ⟨rfl, _⟩ | ⟨_, h0⟩
          · exact absurd rfl hj
          · exact h0
        rw [hcs_ne _ hne_id] at hj_last
        have hli0 := ((slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot0).slot_wf).listener
        have hft0 := ((slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot0).slot_wf).connected
        have hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId j r') r' c := by
          cases hst : r'.state with
          | Closed => exact (hj_live hst).elim
          | Listen =>
            obtain ⟨_, inc0, hl0, hrm0, _⟩ := hli0 hst
            rw [hj_last] at hl0
            obtain rfl := Option.some.inj hl0
            exact hrm0
          | SynSent | SynReceived | TimeWait | Established | FinWait1 | FinWait2
          | CloseWait | Closing | LastAck =>
            have h4 : HasFourTuple r'.state := by rw [hst]; trivial
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              _, _, _, _, inc0, hl0, hrm0, _⟩ := hft0 h4
            rw [hj_last] at hl0
            obtain rfl := Option.some.inj hl0
            exact hrm0
        exact Or.inr ⟨hj, hne_id, hslot0, hj_live, hj_last, hrm0⟩
    · exact Or.inl ⟨⟨[], by rw [show inc'.proto = inc.proto from hproto']; simp, by simp, by simp⟩,
        ⟨i, restarted, hSlot2, hlive', hid_eq, hrm''⟩⟩
    · intro e he t err hne
      obtain rfl := List.mem_singleton.mp he
      unfold TcpLayerTopTimersTickCloseLog.closeEv at hne
      cases hne
  exact ⟨esIdle, cs'', hRel', hR'', hRows', hnb', hdue',
    .of_at hAt (timerMade_of_closeEvs (E := [_]) fun e he => by
      obtain rfl := List.mem_singleton.mp he
      exact ⟨rfl, rfl⟩), hOnTime, hcs_ne, fun inc0 h0 => by
    rw [hlast] at h0
    obtain rfl := Option.some.inj h0
    exact ⟨cv, hsFit.2, rfl⟩⟩

end ReceiptAndPlus

end TcpLayerTopTimersIdleRestart
