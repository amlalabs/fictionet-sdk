import TcpLayer.Inv.TopInv.RtoFloor
import TcpLayer.Effect.Output.BackoffMark
import TcpLayer.Lemmas.Row.Recovery.Waits
import TcpLayer.Lemmas.Timers.Tick.Row.Unexpired
import TcpLayer.Lemmas.Handshake.StatusSet.ArmIdle
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Persist
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.WindowClause
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Records
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Rmi
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.Probe.Host
import TcpLayer.Lemmas.PathRetry.Cancel
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Inv.TopInv.RowDefs.SlotWfFrameFlight

/-! # TcpLayerTopTimersTickDeferredReceipt: the backoff branch -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCalmTail (WaitsFirstProbe slotInv_tick_tail tick_ack_cases)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)
open TcpLayerTopTimersTickCloseRel (closeEntries closeEntries_close proj_closeEntries
  tick_close_rel_of_cs)
open TcpLayerTopTimersTickCloseSlot (slotInv_closed)
open TcpLayerTopTimersTickCloseRow (tick_premises bumped_le coldTx_close_row coldRx_close_row
  ringWf_cleared runsInv_cleared)
open TcpLayerTopTimersTickCloseR2Row (idle_kept_shape coldMaskSound_r2_cleared
  coldMaskSound_clearLimitedTransmit tick_tail_closed)
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond timerCloseEntries
  proj_timerCloseEntries endpointTraceUntimed_and_noPending_append_timer_close
  validTraceUntimed_snoc_closed)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount rtoExpiryCount_of_eligible)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row ended_of_nextStart_listen)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred
  DeferredDeadlineDue backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
  karn_sync_backoff)
open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

open TcpLayerTopTimersTickProbe (ProbeReady TimersLogged written)

namespace TcpLayerTopTimersTickDeferredReceipt

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section UnifiedBranches

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A backoff that touches neither the congestion state nor the window logs entries of timers only. -/
private theorem backoff_timerOnly (t : Nat) (advice report : Bool) :
    ∀ e ∈ (rtoBackoffEntries t none false advice report : List (Entry Msg)), TcpLayerTopTimersTickProbe.TimerOnly e := by
  cases advice <;> cases report <;>
    simp [rtoBackoffEntries_eq, backoffRest, TcpLayerTopTimersTickProbe.TimerOnly]

/-- The retry of a first segment that still waits, below R2: the host with the retry's row
`row1` in the slot keeps its records, the retry logs entries of timers only, and `row1` is ready
for a probe when it probes. -/
theorem deferred_backoff_branch
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hidle : IdleNoClose row now)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped rowRto ∨ persist = rowRto.timers.persist ∨
      (persist = TcpEffect.probeAt rowRto ∧ WaitsFirstProbe rowRto))
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hafter : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (past : row1.retrans.probe_ms = 0#u64 → ProbePast now row1)
    (hnoR2 : ¬ RtoR2Hit row now)
    (hinputs : DeferredHostInputs mem s cs) :
    ∃ es cs',
      TcpTopRel mem laws config key cookieKey deviceMtu (written s back row1) (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu (written s back row1) cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws (written s back row1) cs' (l ++ es) ∧
      DueInv deviceMtu mem laws (written s back row1) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧
      TimersLogged (cs (slotRecordId at_ row)) (cs' (slotRecordId at_ row)) ∧
      row1.state = row.state ∧ row1.generation = row.generation ∧
      (TcpEffect.probing row1 = true → ProbeReady row1 now) := by
  have hRows := rowsPlus.1
  have harmed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, _, hbackoffSpec⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hnoR2Ready : ¬ R2Hit ready now := fun hr => hnoR2 ((r2Hit_ready_iff hready).mp hr)
  have rr := readyRowFields_of hready
  have rf := readyFields_of hready
  have hunaReady : ready.send.max = ready.send.una := by rw [rr.send]; exact huna.symm
  rcases hbackoffSpec hnoR2Ready with ⟨_, hwaiting⟩ | ⟨hne, _⟩
  · clear hbackoffSpec
    classical
    let r1Hit : Prop := R1Hit ready now
    let marked : conn.Conn Bf Rn :=
      if r1Hit then
        { clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) with
          incarnation.cold_mask := if ready.retrans.r1_advised then (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask
            else (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { ready.retrans with
            retransmissions := rtoExpiryCount ready, r1_advised := true, negative_advice_owed := true },
          reports := r1Reports ready }
      else
        { clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) with
          incarnation.retrans := { ready.retrans with retransmissions := rtoExpiryCount ready } }
    have hwaitMarked : TcpLayerTopTimersTickRto.WaitingBackoff
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        marked rowRto now := by
      have ite_conn_left_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
          P → @ite _ P inst a b = a := fun _ _ _ h => ite_eq_left h
      have ite_conn_right_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
          ¬ P → @ite _ P inst a b = b := fun _ _ _ h => ite_eq_right h
      by_cases h1 : r1Hit
      · simp only [marked, h1, ↓reduceIte]
        have h1' := h1; unfold r1Hit R1Hit at h1'; dsimp only at h1'
        rw [ite_conn_left_any _ _ _ h1'] at hwaiting
        exact hwaiting
      · simp only [marked, h1, ↓reduceIte]
        have h1' := h1; unfold r1Hit R1Hit at h1'; dsimp only at h1'
        rw [ite_conn_right_any _ _ _ h1'] at hwaiting
        exact hwaiting
    clear hwaiting
    obtain ⟨rtt', deadline, hrttBnd, hrtoVal, hrtoLo, hrtoHi, hssVal, hdeadVal, hidleCases⟩ :=
      hwaitMarked
    have hr1Iff : r1Hit ↔ RtoR1Due row now := r1Hit_ready_iff hready
    have hcmMarked : ColdMaskSound marked ∧
        (marked.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      have hcmCleared := coldMaskSound_clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) hready.cold_sound
      have hdefReady : (ready.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        refine hready.deferred_bit.trans ?_
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        rw [hrI]
      have hdefCleared : ((clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
        (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred (TcpLayerRetransmitTimeout.retransmitCancelled ready)).trans hdefReady
      by_cases hr1 : r1Hit
      · simp only [marked, hr1, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · exact coldMaskSound_r2_cleared (row := clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)) hcmCleared 255#u8
            (by rewrite [conn.COLD_TX_eq]; decide) (by rewrite [conn.COLD_RX_eq]; decide)
            (by
              apply UScalar.eq_of_val_eq
              rw [UScalar.val_and]
              have hlt : (if ready.retrans.r1_advised = true then (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask
                  else (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask ||| conn.COLD_RX).val < 2 ^ 8 := by
                have hb := (if ready.retrans.r1_advised = true then (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask
                  else (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask ||| conn.COLD_RX).hBounds
                dsimp only [UScalar.max, UScalarTy.numBits] at hb; omega
              exact (Nat.mod_eq_of_lt hlt).symm.trans (Nat.and_two_pow_sub_one_eq_mod _ 8).symm)
            (fun ht => by simpa [coldTx, clearLimitedTransmit] using ht)
            (fun ha _ => by unfold coldRx; simp [ha])
        · exact (TcpLayerTopTimersTickRto.r1_cold_mask_deferred ready.retrans.r1_advised
            (clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask).trans hdefCleared
      · simp only [marked, hr1, ↓reduceIte]
        refine ⟨?_, hdefCleared⟩
        exact ⟨fun ht => hcmCleared.1 (by simpa [coldTx] using ht),
          fun hr => hcmCleared.2 (by simpa [coldRx] using hr)⟩
    have hmarkedSc : marked.send_cold = { ready.send_cold with
        limited_sent := marked.send_cold.limited_sent,
        limited_credit := marked.send_cold.limited_credit } := by
      dsimp only [marked, clearLimitedTransmit]
      by_cases h1 : r1Hit <;> simp only [h1, ↓reduceIte]
    have hdaMarked : TcpEffect.DelayedAck row marked := by
      by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
        exact rr.delayed_ack.trans_same rfl rfl
    have hdaRowRto : TcpEffect.DelayedAck row rowRto := by
      have hmst : marked.incarnation.state = row.incarnation.state := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.state
      have hmsnd : marked.incarnation.send = row.incarnation.send := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.send
      rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, hdaWait, _, _⟩
      · exact hdaMarked.trans_same rfl rfl
      · exact hdaMarked.trans
          (match hdaWait with
            | .kept (ack_owed := a) (timer := t) => .kept a t
            | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
                (ack_owed := a) (timer := t) => .owedNow e f d a t)
          hmst hmsnd
    have hwf : WaitingRowFields row rowI row1 marked rtt' deadline now := by
      have hmarkedEq :
          marked.state = row.state ∧ marked.send = row.send ∧ marked.rtt_config = row.rtt_config ∧
          marked.settings = row.settings ∧ marked.reopen = row.reopen ∧ marked.opened = row.opened ∧
          marked.probe_answered = row.probe_answered ∧ marked.idle = row.idle ∧
          marked.keep_alive_ms = row.keep_alive_ms ∧ marked.user_timeout_ms = row.user_timeout_ms ∧
          marked.now = now ∧ marked.generation = row.generation ∧ marked.ends = row.ends ∧
          marked.bound = row.bound ∧ marked.reset = row.reset ∧ marked.congestion = row.congestion ∧
          marked.cc = row.cc ∧ marked.agreed = row.agreed ∧ marked.recv = row.recv ∧
          marked.recv_cold = row.recv_cold ∧ marked.send_buffer = row.send_buffer ∧
          marked.recv_buffer = row.recv_buffer ∧ marked.early = row.early ∧ marked.sacked = row.sacked ∧
          marked.karn = row.karn ∧ marked.resend = row.resend ∧
          (∀ reduced : U64, { marked.ecn with reduced_until := reduced } =
            { row.ecn with timer_hold := false, reduced_until := reduced }) ∧
          marked.probes_unanswered = row.probes_unanswered ∧ marked.last_heard = row.last_heard ∧
          marked.retrans.retry_since = row.retrans.retry_since ∧ marked.tw_at_far = row.tw_at_far ∧
          marked.ack_delay_ms = row.ack_delay_ms ∧ marked.challenge = row.challenge ∧
          marked.tx_base_sum = row.tx_base_sum ∧ marked.tx_max_len = row.tx_max_len ∧
          marked.tos = row.tos ∧ marked.hop_limit = row.hop_limit ∧ marked.nagle = row.nagle ∧
          marked.has_rx_ack_window = row.has_rx_ack_window ∧
          marked.last_rx_ack_window = row.last_rx_ack_window ∧
          marked.ts_recent = row.ts_recent ∧ marked.last_ack_sent = row.last_ack_sent ∧
          marked.timers.time_wait = row.timers.time_wait ∧
          marked.timers.persist = row.timers.persist ∧
          marked.owes = true ∧ marked.keep_alive_from = rowI.keep_alive_from ∧
          marked.keep_alive_owed = rowI.keep_alive_owed := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
          exact ⟨rr.state, rr.send, rr.rtt_config, rr.settings, rr.reopen, rr.opened,
            rr.probe_answered, rr.idle, rr.keep_alive_ms, rr.user_timeout_ms, rr.now,
            rr.generation, rr.ends, rr.bound, rr.reset, rr.congestion, rr.cc, rr.agreed,
            rr.recv, rr.recv_cold, rr.send_buffer, rr.recv_buffer, rr.early, rr.sacked,
            rr.karn, rr.resend, hready.ecn_with_reduction, rr.probes_unanswered, rr.last_heard,
            congrArg conn.RetransLimits.retry_since rr.retrans, rr.tw_at_far, rr.ack_delay_ms, rr.challenge, rr.tx_base_sum,
            rr.tx_max_len, rr.tos, rr.hop_limit, rr.nagle, rr.has_rx_ack_window,
            rr.last_rx_ack_window, rr.ts_recent, rr.last_ack_sent,
            rr.timers_time_wait, rr.timers_persist, rr.owes,
            rf.keep_alive_from, rf.keep_alive_owed⟩
      obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18,
        m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36,
        m37, m38, m39, m40, m41, m42, m44, m45, m47, m48, _⟩ := hmarkedEq
      have mIsn : marked.isn = row.isn := by
        have hri := ready_isn hready
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact hri
      have mChosen : marked.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
        have hrc := ready_isn_chosen_at hready
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact hrc
      have mNextRtt : marked.next_rtt_config = row.next_rtt_config := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.next_rtt_config
      have mLp : marked.listener_port = row.listener_port := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.listener_port
      have mOwner : marked.orphaned = row.orphaned := by
        by_cases hit : r1Hit <;> simp only [marked, hit, ↓reduceIte] <;> exact rr.orphaned
      have mEnded : marked.incarnation.ended = row.incarnation.ended := by
        by_cases hit : r1Hit <;> simp only [marked, hit, ↓reduceIte] <;> exact rr.ended
      have mFh : marked.retrans.first_handoff = row.retrans.first_handoff := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
          exact congrArg (·.first_handoff) rr.retrans
      have mProbe : marked.retrans.probe_seen = row.retrans.probe_seen ∧
          marked.retrans.probe_ms = row.retrans.probe_ms ∧
          marked.retrans.probe_owed = row.retrans.probe_owed := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
          exact ⟨congrArg (·.probe_seen) rr.retrans, congrArg (·.probe_ms) rr.retrans,
            congrArg (·.probe_owed) rr.retrans⟩
      have mCount : marked.retrans.probe_since = row.retrans.probe_since ∧
          marked.retrans.retransmissions = rtoExpiryCount row ∧
          (marked.retrans.r1_advised = true → RtoR1Due row now ∨ row.retrans.r1_advised = true) := by
        rw [← rtoExpiryCount_ready hready, ← rr.retrans]
        by_cases hit : r1Hit <;> simp only [marked, hit, ↓reduceIte]
        · exact ⟨trivial, trivial, fun _ => .inl ((r1Hit_ready_iff hready).mp hit)⟩
        · exact ⟨trivial, trivial, .inr⟩
      have hpersRowRto : rowRto.timers.persist = row.timers.persist := by
        rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> exact m45
      have hfirst (first : WaitsFirstProbe rowRto) : WaitsFirstProbe row := by
        obtain ⟨state, send, buffer, ms⟩ : rowRto.state = row.state ∧ rowRto.send = row.send ∧
            rowRto.send_buffer = row.send_buffer ∧ rowRto.retrans.probe_ms = row.retrans.probe_ms := by
          rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> exact ⟨m1, m2, m21, mProbe.2.1⟩
        exact ⟨state ▸ first.live, (TcpEffect.probing_frame send (congrArg (·.len) buffer)).symm.trans first.probing,
          ms.symm.trans first.unprobed, hpersRowRto ▸ first.runs⟩
      have hprobeAt (first : WaitsFirstProbe rowRto) : TcpEffect.probeAt rowRto = TcpEffect.probeAt row1 := by
        have unprobed : row1.retrans.probe_ms = 0#u64 := by rw [hafter]; exact first.unprobed
        rw [TcpEffect.probeAt_of_unprobed first.unprobed, TcpEffect.probeAt_of_unprobed unprobed, hafter]
        rfl
      have hackFacts : (ackAt = seq.FAR ∨ ackAt = row.timers.ack) ∧
          (ack = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) ∧
          (row.ack_owed = true → ack = true) := by
        split at hack
        · rename_i hdueAck
          obtain ⟨rfl, rfl⟩ := hack
          refine ⟨Or.inl rfl, fun _ => Or.inr (fun hf => by
            rcases hdaRowRto.timer_cases with hfar | hsame
            · rw [hfar] at hdueAck; exact Nat.lt_irrefl _ hdueAck.2
            · rw [hsame, hf] at hdueAck; exact Nat.lt_irrefl _ hdueAck.2),
            fun _ => rfl⟩
        · obtain ⟨rfl, rfl⟩ := hack
          exact ⟨hdaRowRto.timer_cases, hdaRowRto.owed_origin, hdaRowRto.owed_mono⟩
      have hlkaM : marked.last_keep_alive = row.last_keep_alive := by
        have hm : marked.last_keep_alive = ready.last_keep_alive := by
          by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
        rw [hm, rf.last_keep_alive]
        have hk := TcpLayerTopTimersTickCalmIdle.idleKept_last_keep_alive hready.idle
        exact hk
      have hmz : (row.send_cold.limited_credit ≠ 0#u8 →
          (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) →
          marked.send_cold.limited_credit = 0#u8 := by
        intro hl
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        have hz := TcpLayerTopTimersTickRto.clearLimitedTransmit_credit_zero ready (fun c => by
          rw [hready.limited_bit, hrI]
          exact hl (by rw [rr.send_cold] at c; exact c))
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact hz
      have hmiw : (marked.cold_mask.val &&& conn.COLD_IW.val) =
          (row.cold_mask.val &&& conn.COLD_IW.val) := by
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        have hz := TcpLayerTopTimersTickRto.clearLimitedTransmit_iw ready
        have hr : (ready.cold_mask.val &&& conn.COLD_IW.val) =
            (row.cold_mask.val &&& conn.COLD_IW.val) := by rw [hready.iw_bit, hrI]
        have hrxiw : ∀ m : U8, ((m ||| conn.COLD_RX).val &&& conn.COLD_IW.val) =
            (m.val &&& conn.COLD_IW.val) := by
          intro m
          have h0 : conn.COLD_RX.val &&& conn.COLD_IW.val = 0 := by
            rewrite [conn.COLD_RX_eq, conn.COLD_IW_eq]; decide
          rw [UScalar.val_or, Nat.and_or_distrib_right, h0, Nat.or_zero]
        by_cases h1 : r1Hit
        · by_cases ha : ready.retrans.r1_advised = true
          · simp only [marked, h1, ha, ↓reduceIte]; exact hz.trans hr
          · simp only [marked, h1, ha, ↓reduceIte, Bool.false_eq_true]; rw [hrxiw]; exact hz.trans hr
        · simp only [marked, h1, ↓reduceIte]; exact hz.trans hr
      have mFlight : marked.flight = TcpEffect.flightCancelled row.flight := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
          exact congrArg TcpEffect.flightCancelled rr.flight
      rcases hidleCases with ⟨_, rfl⟩ | ⟨hon, ko, _, _, _, _, _, _, hko, _, _, rfl⟩ <;> rw [hafter] <;>
        exact {
          marked_credit_zero := hmz,
          cold_iw := (TcpEffect.backoffColdMask_and marked conn.COLD_IW
            (by simp [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq])).trans hmiw,
          state := m1, send := m2, rtt := rfl, rtt_config := m3, settings := m4, reopen := m5,
          opened := m6, probe_answered := m7, idle := m8, keep_alive_ms := m9,
          user_timeout_ms := m10, now := m11, generation := m12, ends := m13, bound := m14, listener_port := mLp,
          reset := m15, congestion := by rw [← m16, ← m2], cc := m17, agreed := m18,
          send_cold := by show { marked.send_cold with sack_dups := 0#u8 } = _; rw [hmarkedSc, rr.send_cold]
          recv := m19, recv_cold := m20, send_buffer := m21, recv_buffer := m22, early := m23,
          sacked := m24, karn := m25, resend := m26, ecn := by simp [m27, m2], probes_unanswered := m28,
          last_heard := m29, retry_since := m30, tw_at_far := m31, ack_delay_ms := m32,
          challenge := m33, tx_base_sum := m34, tx_max_len := m35, tos := m36, hop_limit := m37,
          nagle := m38, has_rx_ack_window := m39, last_rx_ack_window := m40, ts_recent := m41,
          last_ack_sent := m42, timers_retransmit := rfl, timers_time_wait := m44, owes := m47,
          reports := rfl, retrans := rfl,
          cold_mask := rfl, keep_alive_from := m48,
          last_keep_alive := hlkaM, keep_alive_owed := by first | exact Or.inl rfl | (cases ko <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl, hon, hko.mp rfl⟩), timers_ack_cases := hackFacts.1, ack_owed_imp := hackFacts.2.1,
          ack_owed_mono := hackFacts.2.2,
          timers_persist_cases := hpers.imp id (.imp (·.trans hpersRowRto) fun probe =>
            ⟨probe.1.trans (hafter ▸ hprobeAt probe.2), hfirst probe.2⟩),
          timers_wake_eq := hw, isn := mIsn, first_handoff := mFh,
          probe_seen := mProbe.1, probe_ms := mProbe.2.1, probe_owed := mProbe.2.2,
          probe_since := mCount.1, retransmissions := mCount.2.1, r1_advised := mCount.2.2,
          isn_chosen_at := mChosen,
          next_rtt_config := mNextRtt, orphaned := mOwner, ended := mEnded, flight := mFlight }
    have hcold1 : ColdMaskSound row1 := by
      refine ⟨fun ht => ?_, fun hr => ?_⟩
      · rw [hwf.cold_mask, TcpEffect.backoffColdMask_and marked conn.COLD_TX
          (by simp [conn.COLD_DEFERRED_eq, conn.COLD_TX_eq])]
        exact hcmMarked.1.1 (by
          unfold coldTx at ht ⊢
          rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rw [hafter] at ht <;> exact ht)
      · rw [hwf.cold_mask, TcpEffect.backoffColdMask_and marked conn.COLD_RX
          (by simp [conn.COLD_DEFERRED_eq, conn.COLD_RX_eq])]
        exact hcmMarked.1.2 (by
          unfold coldRx at hr ⊢
          rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> (rw [hafter] at hr; dsimp only [conn.Conn.send_cold] at hr ⊢; simp only [show (0#u8).val = 0 from rfl, Nat.lt_irrefl, decide_false, Bool.or_false] at hr; cases hsd : decide (0 < marked.incarnation.send_cold.sack_dups.val) <;> simp only [hsd, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false] at hr ⊢ ; exact hr))
    set nm := slotRecordId at_ row
    set p := endsToPair row.ends
    let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
    let rep : Bool := na && !row.retrans.r1_advised &&
      (match row.settings.reports with | .On => true | .Off => false)
    let entriesB : List (Entry Msg) := waitingBackoffEntries row now
    have hentriesB : entriesB = rtoBackoffEntries now.val none false na rep := rfl
    let es : List (CallsEv Msg) := entriesB.map (closeEv nm p)
    have hci := hRel.clock_inv
    have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
    have hutMs := hS.slot_wf.user_timeout_ms_ok
    have hF := hS.slot_wf.connected
    obtain ⟨h1, hiss, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, _, _, _,
      b21, hus, houtS, _, hchk, hcw, hfin, hrecvR, hps, inc, hlast, hm, hgen⟩ := hF hft
    have unprobed : row.retrans.probe_ms = 0#u64 := by_contra fun probed =>
      nomatch hdef.symm.trans ((hm.window_probe_sync.asks hft hntw).handoff probed)
    obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
    have hnm : nm ∈ names (toHostLog l) := hm.in_names
    have hmem : inc ∈ cs nm := by rw [hcs]; simp
    have hok : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) :=
      (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
    have ⟨net, hnet, _, htr0⟩ := hok
    have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val := by
      rw [← hnow]; exact hci.host_time_le
    have htimes : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val :=
      TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnm)
        (fun x hx ta hta => hhost_t _ (TcpLayerTopRecoverable.mem_subLog hx) ta hta) inc hmem
    obtain ⟨hrec, horig, hfinPast⟩ := hinputs at_ row hslot inc hlast
    have hpair : p = inc.pair := hm.pair_eq hft
    obtain ⟨o, origin, _, clock, _, _⟩ := horig.origin_shape hft huna hdef
    have entryTimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
    have retryLe : row.retrans.retry_since.val ≤ now.val :=
      clock ▸ TcpLayerTopTimersRtoRfc.deferred_origin_time_le entryTimes o origin
    have waits := hrec.waits hm hft (hF hft) hfinPast htr0
    have unexpired := TcpLayerTopTimersTickRow.unexpired_at_retransmit hS hm hft hntw waits
      (hRel.no_wire_close_entries hR hm hmem)
      hidle.1 hidle.2.1 ⟨hret, hretFar⟩
    obtain ⟨hok', hno', hproto'⟩ := deferred_backoff_ok hm hft hntw hiss huna hdef
      hS.retrans_limits_wf hrec waits horig retryLe (hps.imp id (fun h0 => h0.trans hle))
      hret unexpired hnoR2 hok htimes harmed
    let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
    let cs' : Nat → List (Inc Msg) := TcpLayerTopTimersTickReads.csAppend cs nm pre inc (entriesB.map Ev.entry)
    have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
      rw [toHostLog_append, toHostLog_closeEvs]
      refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens hR hnm hcs hpair entriesB
        hhost_t ?_ ?_ ?_ ?_ hRows.handOffs_complete ?_ hok'
      · intro e he; rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
      · intro e he; rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
      · intro t0 ht0; rcases mem_backoff ht0 with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
      · intro hend
        change ended inc'.proto = true at hend
        rw [hproto', hm.not_ended] at hend; cases hend
      · intro u member; rcases mem_backoff member with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
    have hcongClean := cong_clean_of_row hm hiss huna h8 htr0
    -- The keep-alive timer is reached only where a keep-alive may go, so its start stands.
    have keepFrom : row1.keep_alive_from = row.keep_alive_from := by
      rw [hwf.keep_alive_from]
      rcases hready.idle with rfl | ⟨r1, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, armed, ⟨⟩ | ⟨⟩ | ⟨not_owed⟩⟩
        · rfl
        · rfl
        · rfl
        · rw [(hS.idle_deadlines_exact.2.2.2.1 rearmed.idle_on).1] at armed
          exact (not_owed (TcpLayerTopTimersBackoffIdle.keepAliveDeadline_lt_far armed).1).elim
    have hkeepFromNow : row1.keep_alive_from.val ≤ now.val := keepFrom ▸ b21.trans hle
    have hbounds : HasFourTuple row.state → RowBounds row := fun _ =>
      ⟨hiss, h3.trans h4, (span_of_room h6)⟩
    have hmarkedRtt : marked.rtt = row.rtt := by
      by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.rtt
    have hmarkedSend : marked.send = row.send := by
      by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.send
    have hrm1 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) nm row1 inc' :=
      deferred_backoff_rmi hm hbounds hcongClean hft hntw hiss huna h5 hdef hle hpair
        hrec waits horig htr0 hno' hproto' hwf (by rw [hrtoVal, hmarkedRtt])
        (by rw [hssVal, hmarkedRtt, hmarkedSend]) keepFrom
    have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
    have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
    have hE : ∀ e ∈ entriesB, TcpLayerTopTimersTickCloseLog.CloseEntry now.val e := waitingBackoff_closeEntry
    obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
    have hpendReports : ∀ r0, r0 ∈ rowPendingReports row1 ↔
        r0 ∈ rowPendingReports row ∨ (rep = true ∧ r0 = .excessiveRetransmission) := by
      have hrepEq : rep = (if r1Hit then !row.retrans.r1_advised &&
          (match row.settings.reports with | .On => true | .Off => false) else false) := by
        dsimp only [rep, na]
        by_cases h1 : RtoR1Due row now
        · rw [decide_eq_true h1, ite_eq_left (hr1Iff.mpr h1)]; rfl
        · rw [decide_eq_false h1, ite_eq_right (fun h => h1 (hr1Iff.mp h))]; rfl
      intro r0
      rw [hrepEq]
      by_cases h1 : r1Hit
      · have hB : row1.reports = r1Reports row := by
          rw [hwf.reports]; simp only [marked, h1, ↓reduceIte]
          unfold r1Reports; rw [rr.retrans, rr.settings, rr.reports]
        simp only [h1, ↓reduceIte]
        have hEq : rowPendingReports row1 = rowPendingReports { row with reports := r1Reports row } := by
          unfold rowPendingReports; rw [hB]
        rw [hEq]; exact rowPendingReports_r1_mem row r0
      · have hB : row1.reports = row.reports := by
          rw [hwf.reports]; simp only [marked, h1, ↓reduceIte]; exact rr.reports
        simp only [h1, ↓reduceIte, Bool.false_eq_true, false_and, or_false]
        unfold rowPendingReports; rw [hB]
    have hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
        (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
        ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
          ∀ n r, (n, r) ∈ prs' ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports row1) := by
      have foldReports (na0 rep0 : Bool) (prs : List (Nat × Report)) :
          pendingReportsFrom prs
            ((rtoBackoffEntries now.val none false na0 rep0 : List (Entry Msg)).map (closeEv nm p)) =
          some (if rep0 then upsertReport prs nm .excessiveRetransmission else prs) := by
        cases na0 <;> cases rep0 <;> rfl
      have hpf : ∀ prs, pendingReportsFrom prs es =
          some (if rep then upsertReport prs nm .excessiveRetransmission else prs) := by
        intro prs; dsimp only [es]; rw [hentriesB]; exact foldReports na rep prs
      intro prs hprs0 hnd hmem0
      refine ⟨if rep then upsertReport prs nm .excessiveRetransmission else prs, ?_, ?_, ?_⟩
      · unfold pendingReports at hprs0 ⊢
        rw [pendingReportsFrom_append, hprs0, Option.bind_some, hpf]
      · cases hrep : rep
        · exact hnd
        · exact (TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).1
      · intro n r
        cases hrep : rep with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hn : n = nm
          · subst n
            simp only [hmem0, hpendReports, hrep, Bool.false_eq_true, false_and, or_false,
              ne_eq, not_true_eq_false, and_false, false_or, true_and]
          · simp only [hn, ne_eq, not_false_eq_true, and_true, false_and, or_false]
        | true =>
          simp only [↓reduceIte]
          rw [(TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).2]
          by_cases hn : n = nm
          · subst n
            constructor
            · rintro (heq | hmem')
              · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inr ⟨hrep, rfl⟩)⟩
              · exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inl ((hmem0 r).1 hmem'))⟩
            · rintro (⟨_, hne⟩ | ⟨_, hr1⟩)
              · exact (hne rfl).elim
              · rcases (hpendReports r).1 hr1 with hold | ⟨_, rfl⟩
                · exact Or.inr ((hmem0 r).2 hold)
                · exact Or.inl rfl
          · constructor
            · rintro (heq | hmem')
              · exact (hn (Prod.mk.inj heq).1).elim
              · exact Or.inl ⟨hmem', hn⟩
            · rintro (⟨hmem', _⟩ | ⟨heq, _⟩)
              · exact Or.inr hmem'
              · exact (hn heq).elim
    obtain ⟨_, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
    have hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [] := by
      have hp0 := hp2 at_ row hslot
      by_cases h1 : r1Hit
      · have hB : row1.reports = r1Reports row := by
          rw [hwf.reports]; simp only [marked, h1, ↓reduceIte]
          unfold r1Reports; rw [rr.retrans, rr.settings, rr.reports]
        exact TcpLayerTopTimersTickReturnEvents.pending_r1 hB hp0
      · have hB : row1.reports = row.reports := by
          rw [hwf.reports]; simp only [marked, h1, ↓reduceIte]; exact rr.reports
        simpa only [rowPendingReports, hB] using hp0
    have hidleBounds :
        (row1.user_timeout_at ≠ seq.FAR → row1.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row1.state ∧
          (TcpEffect.undelivered row1 = true ∨
        (row1.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row1.probes_unanswered.val))) ∧
        (row1.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive row1 ∧
          ∃ t_arm, t_arm ≤ row1.now.val ∧ t_arm < row1.timers.idle.val) ∧
        row1.timers.idle.val = min row1.keep_alive_at.val row1.user_timeout_at.val ∧
        (row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No) ∧
        (row1.idle = .Off → row1.keep_alive_at = seq.FAR ∧ row1.user_timeout_at = seq.FAR ∧
          row1.keep_alive_owed = .No) ∧
        (row1.idle = .On → row1.keep_alive_at.val = keepAliveDeadline row1 ∧
          row1.user_timeout_at.val = userTimeoutDeadline row1) := by
      have hI : SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ rowI :=
        TcpLayerTopTimersTickCalmIdle.slotInv_idle_kept
          (TcpLayerTopTimersTickCalmIdle.slotInv_owes_true
            (TcpLayerTopTimersTickNow.slotInv_now_bump hS hle (by show now.val ≤ s.clock.val; rw [hnow]))
            hft) hft rfl rfl hready.idle
      have hkaOff1 : row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No :=
        TcpLayerTopTimersBackoffIdle.owed_due_keep_alive_on (t := now.val)
          (hwf.keep_alive_owed.imp_right (fun h => ⟨h.1, h.2.2⟩))
      rcases hidleCases with ⟨hoff, rfl⟩ | ⟨hon, ko, ackOwed, ackAt, ka, ut, idleT, wakeT, hko, -, harm, rfl⟩
      · have hoffRow : row.idle = .Off := by
          have : marked.idle = row.idle := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.idle
          exact this.symm.trans hoff
        have hoffI : rowI.idle = .Off := by
          obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; exact hoffRow
        obtain ⟨hkaF, hutF, -⟩ := hI.idle_deadlines_exact.2.2.1 hoffI
        have hidleF : rowI.timers.idle = seq.FAR := by
          apply UScalar.eq_of_val_eq
          rw [hI.idle_deadlines_exact.1, hkaF, hutF, Nat.min_self]
        have hkaEq : row1.keep_alive_at = seq.FAR := by
          rw [hafter]; change marked.keep_alive_at = seq.FAR
          have : marked.keep_alive_at = ready.keep_alive_at := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
          rw [this, rf.keep_alive_at]; exact hkaF
        have hutEq : row1.user_timeout_at = seq.FAR := by
          rw [hafter]; change marked.user_timeout_at = seq.FAR
          have : marked.user_timeout_at = ready.user_timeout_at := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
          rw [this, rf.user_timeout_at]; exact hutF
        have hidEq : row1.timers.idle = seq.FAR := by
          rw [hafter]; change marked.timers.idle = seq.FAR
          have : marked.timers.idle = ready.timers.idle := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
          rw [this, rf.timers_idle]; exact hidleF
        refine ⟨fun h => (h hutEq).elim, fun h => (h hidEq).elim,
          by rw [hidEq, hkaEq, hutEq, Nat.min_self], hkaOff1,
          fun _ => ⟨hkaEq, hutEq, hwf.keep_alive_owed.resolve_right (fun h => by
            have hi := h.2.1; rw [hwf.idle, hoffRow] at hi; cases hi)⟩,
          fun h => by rw [hwf.idle, hoffRow] at h; cases h⟩
      · have honRow : row.idle = .On := by
          have : marked.idle = row.idle := by
            by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact rr.idle
          exact this.symm.trans hon
        let backed : conn.Conn Bf Rn := { marked with
          incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
          incarnation.congestion.recover := marked.incarnation.send.una,
          incarnation.send_cold.sack_dups := 0#u8,
          incarnation.cold_mask := TcpEffect.backoffColdMask marked,
          incarnation.timers.retransmit := deadline, incarnation.rtt := rtt',
          incarnation.keep_alive_owed := ko,
          incarnation.ack_owed := ackOwed,
          incarnation.timers.ack := ackAt }
        have fits := hS.slot_wf
        have wf := fits.connected hft
        obtain ⟨ka', ut', idleT', wakeT', harm', hidle', -, -, -, -, hka', hut', hutv, hidleV⟩ :=
          TcpLayerTopHandshakeStatusSet.arm_idle_full_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            backed (by simpa only [← hwf.keep_alive_ms, hafter] using fits.keep_alive_ms_ok)
            (by simpa only [← hwf.user_timeout_ms, hafter] using hutMs)
            (by simpa only [← hwf.keep_alive_ms, ← hwf.user_timeout_ms, ← hwf.idle, hafter] using fits.idle_off_iff)
            (by simpa only [hafter] using hkaOff1)
            (fun _ => by simpa only [← hwf.send, hafter] using hiss)
            (fun _ => by
              have times := And.intro hkeepFromNow (And.intro retryLe (wf.last_heard.trans hle))
              simpa only [← hwf.retry_since, ← hwf.last_heard, ← hwf.now, hafter] using times)
            (.inr (.inr fun _ => (by decide : 1 ≤ 1000).trans hrtoLo))
        have same := ok_inj (harm.symm.trans harm')
        obtain rfl : ka = ka' := congrArg (·.incarnation.keep_alive_at) same
        obtain rfl : ut = ut' := congrArg (·.incarnation.user_timeout_at) same
        obtain rfl : idleT = idleT' := congrArg (·.incarnation.timers.idle) same
        refine ⟨?_, ?_, ?_, hkaOff1, fun off => (nomatch (hwf.idle.trans honRow).symm.trans off), fun _ => ?_⟩ <;>
          rw [hafter]
        exacts [hutv, hidleV, hidle', ⟨hka', hut'⟩]
    have hisn1 : row1.isn = row.isn := by
      have hI : ready.incarnation.isn = row.incarnation.isn := by
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        rcases hready.fields_eq with h0 | ⟨_, _, h0, _⟩ <;> rw [h0, hrI]
      have hM : marked.incarnation.isn = ready.incarnation.isn := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
      rw [hafter]
      rcases hidleCases with ⟨_, h0⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h0⟩ <;> rw [h0] <;> exact hM.trans hI
    have hslot1 : SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) s.clock
        (row1.reports.pending || s.reports_owed)
        (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1 := by
      have hid : slotRecordId at_ row1 = nm := by
        dsimp only [nm]; unfold slotRecordId tcpNameId; rw [hwf.generation]
      have hlast' : (cs' (slotRecordId at_ row1)).getLast? = some inc' := by
        rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend,
          TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
      have hact0 : ActiveAt deviceMtu laws cs l at_ row inc := ⟨hlive, hlast, hm⟩
      have hcur : ∀ c, ActiveAt deviceMtu laws cs' (l ++ es) at_ row1 c → c = inc' := fun c hc => by
        have := hc.2.1; rw [hlast'] at this; exact (Option.some.inj this).symm
      have hrm1' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row1) row1 inc' := by
        rw [hid]; exact hrm1
      have hrtoFloor : row1.timers.retransmit ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
          min (t_arm + rtoFloorOf row1) seq.FAR.val ≤ row1.timers.retransmit.val := by
        intro _
        refine ⟨now.val, by rw [hwf.now], ?_⟩
        have floor := rtoFloorOf_le row1
        rw [hwf.rtt, Nat.max_eq_right hrtoLo] at floor
        rw [hwf.timers_retransmit, hdeadVal]
        exact min_le_min_right _ (Nat.add_le_add_left floor _)
      have howed : RowReadyOrDeferred row1 := Or.inl hwf.owes
      have hr2SynEq : row1.retrans.r2_syn_ms = row.retrans.r2_syn_ms := by
        rw [hwf.retrans]
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact congrArg (·.r2_syn_ms) rr.retrans
      have hunaSinceEq : row1.retrans.una_since = row.retrans.una_since := by
        rw [hwf.retrans]
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact congrArg (·.una_since) rr.retrans
      have hretrySinceEq : row1.retrans.retry_since = row.retrans.retry_since := by
        rw [hwf.retrans]
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact congrArg (·.retry_since) rr.retrans
      have hprobeSinceEq : row1.retrans.probe_since = row.retrans.probe_since := by
        rw [hwf.retrans]
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;> exact congrArg (·.probe_since) rr.retrans
      have hcloseRepEq : row1.reports.close = row.reports.close := by
        rw [hwf.reports]
        dsimp only [marked]
        by_cases h1 : r1Hit
        · simp only [h1, ↓reduceIte]
          exact (TcpLayerTopTimersTickReturnRows.r1Reports_close ready).trans
            (congrArg (·.close) rr.reports)
        · simp only [h1, ↓reduceIte]; exact congrArg (·.close) rr.reports
      refine {
        row_now_le := by rw [hwf.now, hnow]
        row_ecn_hold_clock := fun _ _ hold => by rw [hwf.ecn] at hold; cases hold
        row_fresh_isn := hS.row_fresh_isn.of_frame (fun f => by rw [← hwf.reopen]; exact f)
          hwf.isn hwf.state hwf.send hwf.ends hwf.isn_chosen_at (Nat.le_refl _)
        reports_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
        advice_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
        toRowClauses := hS.toRowClauses.frame [.coldMask, .coldTx, .coldRx]
          (by
            row_same <;> first
              | rw [hwf.state]
              | rw [hwf.reset]
              | rw [hwf.send]
              | rw [hwf.recv]
              | rw [hwf.recv_buffer]
              | rw [hwf.ends]
              | rw [hwf.send_cold]
              | rw [hwf.agreed]
              | rw [hwf.settings]
              | rw [hwf.early]
              | rw [hwf.send_buffer]
              | rw [hwf.next_rtt_config])
          (by
            row_rest
            case coldMaskSound =>
              exact hcold1)
        slot_wf := by
          have w := hS.slot_wf
          exact
            w.frame_flight hwf.recv_buffer hwf.send_buffer hwf.early hwf.sacked hwf.recv hwf.send hwf.ack_delay_ms
              hwf.settings hwf.challenge hwf.keep_alive_ms hwf.user_timeout_ms hwf.idle
              (fun hc => absurd (hwf.state.symm.trans hc) hlive)
              (fun hl => absurd (hwf.state.symm.trans hl) (ne_listen_of_ft hft))
              (fun _ => (w.connected hft).frame hwf.send hwf.recv hwf.agreed hwf.send_buffer
                hwf.recv_buffer hisn1 hwf.ends hwf.tx_base_sum hwf.tx_max_len hwf.rtt_config hunaSinceEq
                hprobeSinceEq hwf.retry_since hwf.last_heard (by rw [hwf.now]; exact hle)
                (by rw [hwf.rtt]; exact hrttBnd) (by rw [hwf.rtt]; exact hrtoLo) (by rw [hwf.rtt]; exact hrtoHi)
                (by rw [hwf.now]; exact hkeepFromNow)
                (by rw [hwf.congestion, hwf.cc]; unfold CongestionWf; exact ⟨hcw.1, h1.trans hiss, Nat.lt_of_le_of_lt (h3.trans h4) h5⟩)
                ⟨inc', hlast', hrm1', by rw [hwf.generation]; exact hgen⟩)
              (by rw [hwf.flight, hwf.send, hwf.send_buffer]; exact w.flight.cancelled)
              (by rw [hwf.send_cold])
              (ends := fun gone _ => gone (by rw [hwf.state]; exact hft)) (handoff := hwf.first_handoff)
        reopen_saved_sync := fun inc0 ha htw' => by
          obtain rfl := hcur inc0 ha
          rw [hwf.reopen] at htw'
          obtain ⟨b1, b2, hbSeat⟩ := hS.reopen_saved_sync inc hact0 htw'
          exact ⟨hwf.state.trans b1, hwf.opened.trans b2,
            TcpLayerTopInv.ReopenSeatIss.of_eqs hbSeat hwf.send hwf.reopen hisn1⟩
        rto_floor := fun _ _ hne => hrtoFloor hne
        persist_floor := fun _ _ => hwf.persist_floor (hS.persist_floor inc hact0) hle (hF hft).una_since hunaSinceEq ((by decide : 1 ≤ 1000).trans hrtoLo)
        persist_at_una := fun _ _ => hwf.persist_wake (hS.persist_at_una inc hact0)
        time_wait_exact := fun _ _ htw' => absurd (hwf.state.symm.trans htw') hntw
        time_wait_only := fun inactive => by
          change row1.timers.time_wait = seq.FAR ∧ row1.tw_at_far = false
          rw [hwf.timers_time_wait, hwf.tw_at_far]
          exact hS.time_wait_only (by simpa only [ClosingTimerInactive, hwf.state, hwf.orphaned] using inactive)
        user_timeout_valid := hidleBounds.1
        idle_positive_and_eligible := hidleBounds.2.1
        idle_deadlines_exact := ⟨hidleBounds.2.2.1, hidleBounds.2.2.2.1, hidleBounds.2.2.2.2.1,
          hidleBounds.2.2.2.2.2,
          TcpLayerTopTimersBackoffIdle.kaOwedDue_of_owed_due (t := now.val) (by rw [hwf.now])
            (hwf.keep_alive_owed.imp_right (fun h => ⟨h.1, h.2.2⟩)) hwf.owes⟩
        rtt_min_floor := by simpa only [hwf.rtt_config] using hS.rtt_min_floor
        timers_wake_eq := hwf.timers_wake_eq
        owed_conn_replies := fun _ _ _ => Or.inl howed
        active_open_syn_due := fun _ _ _ _ => Or.inl howed
        ack_deadline_armed := fun inc0 idx rx ha hrx hneed hnoAck => by
          obtain rfl := hcur inc0 ha
          rw [hproto'] at hrx hneed hnoAck
          obtain ⟨c1, c2, c3, hd⟩ := hS.ack_deadline_armed inc idx rx hact0 hrx hneed hnoAck
          refine ⟨by rw [hwf.state]; exact c1, by rw [hwf.state]; exact c2,
            by rw [hwf.state]; exact c3, ?_⟩
          rcases hd with ⟨ho, _⟩ | ⟨ho, _, _⟩ | ⟨hfinA, hdeadA⟩
          · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
          · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
          · rcases hwf.timers_ack_cases with hfar | hsame
            · have hackTrue : row1.ack_owed = true := by
                split at hack
                · rw [hafter]; exact hack.1
                · rw [hafter, hack.1]
                  exact hdaRowRto.owed_of_cleared hfinA
                    (by rw [hafter] at hfar; exact hack.2.symm.trans hfar)
              exact Or.inl ⟨hackTrue, hwf.owes⟩
            · exact Or.inr (Or.inr ⟨hsame.symm ▸ hfinA, hsame.symm ▸ hdeadA⟩)
        unacked_rto_armed := fun inc0 t0 ha heo => by
          obtain rfl := hcur inc0 ha
          rw [hproto'] at heo
          change earliestOutstanding inc.agreed inc.proto = some t0 at heo
          have := TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
          rw [this] at heo; cases heo
        unacked_retransmit_armed := fun _ _ hlt => by
          rw [hwf.send, huna] at hlt
          exact absurd hlt (Nat.lt_irrefl _)
        window_waits := fun inc0 ha => by
          obtain rfl := hcur inc0 ha
          exact backoff_window_waits hwf (hS.window_waits inc hact0) hm hrm1 hrec waits hft hntw (hF hft) hdef hle
            hunaSinceEq ⟨hret, hretFar⟩ (hmarkedRtt ▸ hrtoVal) hdeadVal
        fin_queued_progress := fun _ _ _ => Or.inl howed
        fin_queued_ready := fun _ _ _ _ _ _ => .inl howed
        text_kept := fun _ _ => .of_ready howed
        resend_kept := fun inc0 ha => by
          obtain rfl := hcur inc0 ha
          exact .of_idle (by rw [hwf.send]; exact huna)
            (TcpLayerLetGo.answered_of_idle (by
              rw [hproto']; exact TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna))
            fun _ => by
              rw [hwf.send_cold, hwf.now]
              exact ((hS.resend_kept inc hact0).stamps.come hft).trans hle
        unsent_progress := fun _ _ _ _ _ _ => Or.inl howed
        pending_reset_tracked := fun _ => hwf.owes
        pending_report_pullable := fun inc0 ha hnot => by
          obtain rfl := hcur inc0 ha
          exact (hnot hno').elim }
    let installed : Tcp M Bf Rn Rw Ow := raiseFlags row1 { s with rows := back (some row1) }
    have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) htime
    have hownEs : ∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
      fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
    have hstep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s installed cs cs' l es s.clock.val
        at_ row row1 pre inc inc' :=
      { slot := hslot, at_row := hup.at_row, count := hup.count, other := hup.other,
        generation_eq := hwf.generation,
        cs_nm := hcs,
        cs'_nm := by
          simp only [cs', TcpLayerTopTimersTickReads.csAppend,
            TcpLayerTopTimersTickReads.extendMany, nm, ↓reduceIte, inc', Inc.appendOwn]
        cs'_other := fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn
        start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
        match0 := hm,
        quiet := fun tagged found => by
          rw [hhost, List.mem_map] at found
          obtain ⟨x, hx, rfl⟩ := found
          exact ⟨x, rfl, hxopen x hx, by rw [hnow]; exact hxtime x hx⟩
        clk_le := by rw [hup.clock]
        reports_owed := raiseFlags_ro }
    have hretr : row1.retrans.retry_since = row.retrans.retry_since ∧
        row1.retrans.first_handoff = row.retrans.first_handoff ∧
        row1.retrans.probe_seen = row.retrans.probe_seen ∧
        row1.retrans.probe_since = row.retrans.probe_since ∧
        row1.retrans.retransmissions = rtoExpiryCount row := by
      rw [hwf.retrans]
      by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte] <;>
        exact ⟨congrArg (·.retry_since) rr.retrans, congrArg (·.first_handoff) rr.retrans,
          congrArg (·.probe_seen) rr.retrans, congrArg (·.probe_since) rr.retrans, rtoExpiryCount_ready hready⟩
    have hest : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
      rw [hafter, ← rr.rtt]
      change (RttProofs.tcp rowRto.rtt).estimate = (RttProofs.tcp ready.rtt).estimate
      exact TcpLayerTopTimersTickRto.retransmit_timeout_backoff_estimate _ _ _ _ ready rowRto now
        p4 p5 p6 p7 p8 p9 hnoR2Ready hrto
    have hls : row1.incarnation.last_send = row.incarnation.last_send := by
      have hI : ready.incarnation.last_send = row.incarnation.last_send := by
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        rcases hready.fields_eq with h0 | ⟨_, _, h0, _⟩ <;> rw [h0, hrI]
      have hM : marked.incarnation.last_send = ready.incarnation.last_send := by
        by_cases h1 : r1Hit <;> simp only [marked, h1, ↓reduceIte]
      rw [hafter]
      rcases hidleCases with ⟨_, h0⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h0⟩ <;> rw [h0] <;> exact hM.trans hI
    have hna1 : na = TcpLayerTopTimersTickRtoCond.rtoR1Hit row now := by
      apply Bool.eq_iff_iff.mpr
      rw [TcpLayerTopTimersTickRtoCond.rtoR1Hit_iff]
      exact decide_eq_true_iff
    have hrep1 : TcpLayerTopTimersTickRtoCond.rtoR1Hit row now = true →
        row.retrans.r1_advised = false → row.settings.reports = .On → rep = true := by
      intro hit fresh on
      rw [← hna1] at hit
      simp only [rep, hit, fresh, on, Bool.not_false, Bool.and_self]
    have hadv1 : row1.retrans.r1_advised = true ↔
        row.retrans.r1_advised = true ∨ TcpLayerTopTimersTickRtoShape.RtoR1Due row now := by
      rw [hwf.retrans]
      by_cases h1 : r1Hit
      · simp only [marked, h1, ↓reduceIte, true_iff]
        exact Or.inr (hr1Iff.mp h1)
      · simp only [marked, h1, ↓reduceIte]
        rw [rr.retrans]
        exact ⟨Or.inl, fun h => h.resolve_right (fun d => h1 (hr1Iff.mpr d))⟩
    have logEq : entries inc'.log = entries inc.log ++
        rtoBackoffEntries now.val none false na rep := by
      change entries (Inc.appendOwn inc (entriesB.map Ev.entry)).log = _
      rw [TcpLayerTopFrame.appendOwn_entries, entries_map_entry, hentriesB]
    have hkeep : RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws installed cs' := fun hold =>
      TcpLayerTopRowsInvPlus.recordsInv_after hstep hold
        (expiry := fun before => syn_expiry_backoff before hlive
          (fun listening => by simp [listening, HasFourTuple] at hft)
          logEq rfl harmed hret (hrm1.rto_sync (by rw [hwf.state]; exact hft)).1
          (by rw [hwf.timers_retransmit, hdeadVal, hwf.rtt]))
        (ends := fun _ => .of_four (by rw [hwf.state]; exact hft))
        (retry := fun old => TcpLayerPathRetry.RowRetry.cancelled old hwf.flight
          (congrArg (·.una) hwf.send) (congrArg (·.max) hwf.send) (congrArg (·.fin) hwf.send)
          (fun four => hwf.state ▸ four) rfl logEq
          (fun _ pos low high => absurd (Nat.lt_of_le_of_lt low high)
            (by rw [hwf.send, huna]; exact Nat.lt_irrefl _))
          (fun e found z m same => by
            rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases same)
          (fun e found t' n same => by
            rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases same))
        (deferred_backoff_rowRecords (na := na) (rep := rep) ((hold.records at_ row hslot).last inc hlast)
          hm hft hntw hiss huna
          (fun st => (hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inr st))
          (UScalar.eq_of_val_eq (by have hu := congrArg UScalar.val huna; omega))
          (fun h1 h2 => TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
            (by simpa [TcpLayerTopRowReads.syncedStates] using
              TcpLayerTopRowReads.mem_syncedStates_of_four hft hntw h2 h1) hlast hm)
          hdef horig htr0 hS.slot_wf.sack_board hwf hle hretr.1 hretr.2.1
          hretr.2.2.1 hretr.2.2.2.1 hretr.2.2.2.2 hest hls
          (by rw [hwf.rtt, hrtoVal, hmarkedRtt]) (by rw [hwf.timers_retransmit, hdeadVal, hwf.rtt]) retryLe
          (hS.slot_wf.connected hft).rto_min ⟨hret, hretFar⟩
          hisn1 harmed hadv1 hna1 hrep1)
        (by
          exact orphanDeadlineStep_backoff logEq rfl hwf.state hwf.orphaned
            hwf.timers_time_wait hwf.tw_at_far)
    have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (timer := by rw [hentriesB]; exact TcpLayerTopTimersTickRtoRmiLog.backoff_timer hft)
      (quiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _)
      (receiveQuiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_receiveQuiet _ _ _)
      (stillReopen := fun _ => hwf.reopen)
      (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff (by
        rw [hentriesB]
        exact TcpLayerTopTimersTickRtoRmiLog.backoff_no_handoff))
      (way := TcpLayerTopTimersTickCloseLog.closeEvs_oneWay (by
        rw [hentriesB]
        exact TcpLayerTopTimersTickRtoRmiLog.backoff_oneWay))
      (hdtw := fun _ _ _ _ le => ⟨fun _ => by
        have time := hRel.clock_inv.clock_lt_far
        rw [hnow] at le time
        rw [hwf.timers_retransmit, hdeadVal]
        omega, .of_ne (by rw [hwf.state]; exact hntw), (past (hwf.probe_ms.trans unprobed)).mono (hnow ▸ le)⟩)
      (recordsFit := fun records =>
        (TcpTopRel mem laws config key cookieKey deviceMtu installed (l ++ es) h →
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) records (tcpCookieTags cookieKey) →
        RowsInv mem laws config key cookieKey deviceMtu installed records (l ++ es) →
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val) ∧ records = cs')
      hRel hslot hup raiseFlags_ro raiseFlags_ao
      hwf.generation hwf.ends hwf.bound (Or.inl hwf.reset) hlive (Or.inl hwf.state)
      (fun _ hb => ⟨hlive, by
        rw [hwf.cold_mask, ← UScalar.val_and] at hb
        rw [← hcmMarked.2, ← UScalar.val_and]
        exact (TcpEffect.backoffColdMask_deferred marked).elim (· ▸ hb) fun gone => absurd (congrArg UScalar.val gone) hb⟩)
      hhost (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged_of_close hE) hxopen
      (by rw [hnow]; exact hxtime) (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept hsilent) (by rw [hnow]; exact htime) (fun _ => howed) hprs hpend'
      hR hRows oldNotBefore oldDue (by
        intro _
        refine ⟨cs', inc', hR',
          (fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn),
          ⟨pre, inc, hcs, by simp [cs', TcpLayerTopTimersTickReads.csAppend, nm, inc']; rfl,
            rfl, rfl, rfl, rfl⟩,
          hRows.reopen_no_syn_data nm hnm inc hmem,
          (fun hns => by
            have he := ended_of_nextStart_listen inc'.toConn hns
            change ended inc'.proto = true at he; rw [hproto', hm.not_ended] at he; cases he),
          (by rw [hproto']; exact hRows.all_syns_ws nm hnm inc hmem),
          (by rw [hup.clock]; exact hslot1),
          (fun hc => absurd (hwf.state.symm.trans hc) hlive),
          (fun _ => hrm1),
          ⟨fun post postReads postRows => by
            have htimed := onTime_backoff_of_step (reduced := false) hRel hR hRows post postReads
              postRows hstep hup.clock hlive hwf.state hproto'
              (by simpa only [hnow] using hatNow) hownEs (fun e he t0 fb => by
                obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
                rcases hE e0 he0 with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> intro h0 <;> cases h0)
            simpa only [hnow] using htimed.2.2, rfl⟩⟩)
    obtain ⟨hRelPost, csPost, hRPost, hRowsPost, hnbPost, hduePost, hotherPost, hfit⟩ := framed
    obtain ⟨hfitT, rfl⟩ := hfit
    refine ⟨es, _, hRelPost, hatNow, timerMade_of_closeEvs hownEs, hRPost, ⟨hRowsPost, hkeep rowsPlus.2⟩, hnbPost,
      hduePost, hotherPost, hfitT hRelPost hRPost hRowsPost, ?_, hwf.state, hwf.generation, fun _ => ?_⟩
    · have logged : cs' nm = pre ++ [inc'] := by simp [cs', TcpLayerTopTimersTickReads.csAppend]; rfl
      rw [hcs, logged]
      exact .of_snoc rfl logEq (backoff_timerOnly now.val na rep)
    exact {
      clock := hwf.now
      four := by rw [hwf.state]; exact hft
      notTw := by rw [hwf.state]; exact hntw
      owes := hwf.owes
      finPast := TcpLayerTopRowReads.finPastIss_of_same hfinPast (fun _ => hft)
        (congrArg (·.fin) hwf.send) (congrArg (·.iss) hwf.send) (congrArg (·.max) hwf.send) }
  · exact (hne hunaReady).elim

end UnifiedBranches

end TcpLayerTopTimersTickDeferredReceipt
