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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Conn.Rst.Rows
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Cases
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.RestoreSlot
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Handshake.SynRecv.Resumed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Returns.RowRecordsReturnTwOfRun
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Close.Tw.TickRowTwRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Shape
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Frame.Re.RelOfSlotReincarnateWithRecords
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Events
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Out.TickRowOutReturnTwWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnate
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Close.ReturnTwCloseStepWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Log
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Slot
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Step.ReturnTwKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Shared.HostReadsSnocReincarnate
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Take

/-! # TcpLayerTopTimersTickDeferredReceipt: the return-to-TIME-WAIT branch -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose idleKept_fields ne_closed_of_ft
  ne_listen_of_ft)
open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail tick_ack_cases)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEvs_prs closeEntry_time
  closeEntry_quiet toHostLog_closeEvs)
open TcpLayerTopTimersTickCloseRel (closeEntries closeEntries_close proj_closeEntries
  tick_close_rel_with_timing)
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
open TcpLayerTopTimersTickRtoShape (RtoR2Hit RtoR1Due idleKept_more)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit R1Marked TwDue tick_tail_stopped
  marked_restore_saved)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs)
open TcpLayerTopTimersTickReturnListenClose (closedOf)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopTimersTickReturnTwSlot (twOf twOf_of_marked)
open TcpLayerTopTimersTickReturnTwClose (saved_restore_of_slot saved_ends_of_slot)
open TcpLayerTopTimersTickEcnShape (TickEcnRelease cong_clean_of_row ended_of_nextStart_listen)
open TcpLayerTopTimersTickEcnRfc (ecn_release_deadlines)
open TcpLayerTopTimersTickRtoOk (TickRowRecordsAfter TickRowRecords TickDeferredDue TickHeldDeferred
  DeferredDeadlineDue backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
  karn_sync_backoff reopenBody_backoff)
open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due backToListen_same
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)
open TcpLayerTopTimersTickReturnOut (tick_frame_of_run)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entryTimes incOk_resumedNext)
open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot (incReopens_last_pair)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopHandshakeSynRecvSettle (ListenConflict settle_listen_keep_spec
  settle_listen_close_spec)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv SavedEst ReopenKept)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

section UnifiedBranches
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Branch A (R2 return to saved `TIME-WAIT`): handles a reopened `SYN-RECEIVED` row
with a waiting deferred SYN-ACK whose R2 timer expires (both kept in `TIME-WAIT` and
immediately closed if 2 MSL already elapsed). -/
theorem deferred_return_tw_branch
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true) (hsaved : row.reopen.saved.isSome = true)
    (huna : row.send.una = row.send.max) (hdef : row.retrans.first_handoff = .Deferred)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ now.val)
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hafter : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (hr2 : RtoR2Hit row now)
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
    DeferredR2Installed mem s' at_ row now closed := by
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hntw : row.state ≠ .TimeWait := by rw [hst]; intro h0; cases h0
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises hS hft hready
  obtain ⟨rowRto', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = rowRto' := ok_inj (hrto.symm.trans hok2)
  have hr2Ready : R2Hit ready now := (r2Hit_ready_iff hready).mpr hr2
  have hr1Ready : R1Hit ready now := r1Hit_of_r2Hit hr2Ready
  have rr := readyRowFields_of hready
  obtain ⟨htwSpec, _, _⟩ := hR2 hr2Ready
  obtain ⟨self1, b4, hres, htwDue, hcl, hkeep⟩ := htwSpec ⟨rr.state.trans hst, by rw [rr.reopen]; exact hftw,
    by rw [rr.reopen]; exact hsaved⟩
  rw [ite_conn_left _ _ ?hr1] at hres
  case hr1 => exact hr1Ready
  clear hR2 htwSpec
  obtain ⟨saved, savedRead⟩ := Option.isSome_iff_exists.mp hsaved
  obtain ⟨sameEnds, savedNative⟩ := saved_restore_of_slot hS hst hftw savedRead
  have hnoProbe := savedNative.probe_clear
  have hmark : R1Marked ready
      { clearLimitedTransmit ready with
        incarnation.cold_mask := if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
          else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX,
        incarnation.retrans := { ready.retrans with
          retransmissions := rtoExpiryCount ready, r1_advised := true, negative_advice_owed := true },
        reports := r1Reports ready } now :=
    ⟨fun _ => rfl, fun hn => (hn hr1Ready).elim⟩
  have hpresent : ({ clearLimitedTransmit ready with
      incarnation.cold_mask := if ready.retrans.r1_advised then (clearLimitedTransmit ready).cold_mask
        else (clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX,
      incarnation.retrans := { ready.retrans with
        retransmissions := rtoExpiryCount ready, r1_advised := true, negative_advice_owed := true },
      reports := r1Reports ready } : conn.Conn Bf Rn).reopen.saved = some saved := by
    change ready.reopen.saved = some saved; rw [rr.reopen]; exact savedRead
  have restoredMask : ColdMaskSound self1 :=
    TcpLayerTopTimersTickReturnTwLog.restore_time_wait_cold _ _ _ _ _ _
      (by rw [hpresent]; rfl) hres
  obtain ⟨mask, restoreRun, hmask⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec _ _ _ _ _ saved hpresent
  have hX : self1 = twOf rowI saved mask := by
    have h1 := (ok_inj (hres.symm.trans restoreRun)).trans (twOf_of_marked saved mask hmark hr1Ready)
    have h2 : twOf ready saved mask = twOf rowI saved mask := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rfl
    exact h1.trans h2
  have hselfR := ok_inj (hres.symm.trans restoreRun)
  subst self1
  have hmask' : (mask.val &&& conn.COLD_DEFERRED.val) =
      (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    refine hmask.trans ?_
    refine (TcpLayerTopTimersTickRto.r1_cold_mask_deferred ready.retrans.r1_advised
      (clearLimitedTransmit ready).incarnation.cold_mask).trans ?_
    exact (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred ready).trans hready.deferred_bit
  -- A restored row past its 2 MSL is closed in this same tick (`time_wait_due`); the host step
  -- goes through it with `COLD_DEFERRED` and `COLD_IW` already clear, as `close_row` leaves them.
  obtain ⟨b4s, htwDueS, htwIffS⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (twOf rowI saved mask) now
  obtain rfl : b4 = b4s := ok_inj (htwDue.symm.trans htwDueS)
  obtain ⟨mask0, hm0⟩ : ∃ m : U8, m = (if b4 = true then
      mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) else mask) := ⟨_, rfl⟩
  have hbits := TcpLayerTopInv.clear_deferred_iw_bits mask
  have hmaskLim0 : (mask0.val &&& conn.COLD_LIMITED.val) = (saved.cold_mask.val &&& conn.COLD_LIMITED.val) := by
    have h1 := TcpLayerTopTimersTickRto.restore_time_wait_lim _ _ _ _ _ saved hpresent mask restoreRun
    rw [hm0]
    split
    · rw [TcpLayerTopInv.clear_deferred_iw_limited]; exact h1
    · exact h1
  have hTwDue0 : TwDue (twOf rowI saved mask0) now ↔ TwDue (twOf rowI saved mask) now := by
    unfold TwDue; exact Iff.rfl
  have hcl0 : b4 = true → arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask0 with
        reports := { (twOf rowI saved mask0).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok rowRto := by
    intro hb
    have hc := hcl hb
    have hm : mask0 = mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) :=
      hm0.trans (ite_eq_left hb)
    rw [TcpLayerTopCloseSpec.close_row_spec] at hc ⊢
    rw [← hc, TcpLayerTopTimersTickReturnTwClose.closedRow_twOf_mask rowI saved mask0 mask _
      (by rw [hm, TcpLayerTopInv.clear_deferred_iw_idem])]
  have hkeep0 : b4 = false → rowRto = twOf rowI saved mask0 := by
    intro hb
    rw [hkeep hb, hm0, ite_eq_right (by rw [hb]; exact Bool.false_ne_true)]
  have hmask0' : (mask0.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
    intro hb
    by_cases hb4 : b4 = true
    · rw [hm0, ite_eq_left hb4, hbits.1] at hb; exact absurd rfl hb
    · rw [hm0, ite_eq_right hb4, hmask'] at hb; exact hb
  have restoredMask0 : ColdMaskSound (twOf rowI saved mask0) := by
    by_cases hb4 : b4 = true
    · rw [hm0, ite_eq_left hb4]
      exact TcpLayerTopTimersTickReturnTwClose.twOf_clear_cold rowI saved mask restoredMask
    · rw [hm0, ite_eq_right hb4]; exact restoredMask
  -- A deferred restored row is live at the deferral time: kept only when not due at `now`,
  -- and `deferred_at` is at most the clock.
  have hlive0 : (mask0.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive s.deferred_at (twOf rowI saved mask0) := by
    intro hb
    by_cases hb4 : b4 = true
    · rw [hm0, ite_eq_left hb4, hbits.1] at hb; exact absurd rfl hb
    · have hrowbit : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
        have hb' := hmask0' hb
        obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
        simpa only [hrI] using hb'
      have hne_cl : row.state ≠ .Closed := by rw [hst]; intro h0; cases h0
      have hdm : s.deferred_mask ≠ 0#u8 := fun h0 => by
        apply hRel.host_queue.deferred_rows_sync ⟨at_, row, hslot, hne_cl, hrowbit⟩
        rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
      have hda : s.deferred_at.val ≤ now.val := by
        rw [← hnow]; exact hRel.clock_inv.deferred_clock hdm
      exact TcpLayerTopTimersTickReturnTwStep.deferredTwLive_of_not_twDue
        (fun h => hb4 (htwIffS.mpr (hTwDue0.mp h))) hda
  have hselfR0 := by
    have h2 : twOf ready saved mask0 = twOf rowI saved mask0 := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rfl
    exact h2.symm.trans (twOf_of_marked saved mask0 hmark hr1Ready).symm
  set nm := slotRecordId at_ row
  set p := endsToPair row.ends
  set t := now.val
  set fresh := r1Fresh row
  have hfreshI : r1Fresh rowI = fresh := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; rfl
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = t := by
    dsimp only [t]; rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := by
    dsimp only [t]; rw [← hnow]; exact hci.host_time_le
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
  have hF := hS.slot_wf.connected
  obtain ⟨_, hiss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b21, hus, _, _, _, _,
    _, _, hps, inc, hlast, hm, _⟩ := hF hft
  obtain ⟨_, hreop, stored, pre, prev, found, hcs, hsv, -⟩ := hS.reopen_saved_sync inc
    ⟨ne_closed_of_ft hft, hlast, hm⟩ hftw
  have hstoredEq : stored = saved := Option.some.inj (found.symm.trans savedRead)
  subst stored
  have hcs' : cs nm = (pre ++ [prev]) ++ [inc] := by rw [hcs]; simp
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hmem : inc ∈ cs nm := by rw [hcs']; simp
  obtain ⟨net, hnet, _, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  obtain ⟨hrec, horig⟩ := hinputs at_ row hslot inc hlast
  have hlk : Linked none ((pre ++ [prev, inc]).map Inc.toConn) := by
    have := (hR.1 nm hnm).2.1; rw [hcs] at this; exact this
  have hfol := TcpLayerTopHandshakeSynRecvEndNextRestoreSlot.linked_last_follows none pre prev inc hlk
  obtain ⟨y, z, my, hlastp, hcarry⟩ : ∃ y z my, prev.log.getLast? = some (.entry (.received y my)) ∧
      inc.carried = reopenCarried prev.log z my := by
    have h3 := hfol.2.2
    rw [show inc.toConn.start = .reopened from hreop] at h3
    obtain ⟨y, z, my, last, _, carried⟩ := h3
    exact ⟨y, z, my, last, carried⟩
  have hph : phase inc.agreed inc.proto ≠ .start := by rw [hm.phase_eq]; simp [rowPhase, hst]
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  obtain ⟨o, ho, _, clock, _, _⟩ := horig.origin_shape hft huna hdef
  obtain ⟨hoseq, hprobeSome, hr2Shape⟩ :=
    deferred_r2_meta_helpers hm hft hntw hiss huna hdef horig htr0 ho hr2 armed
  have hcond := deferred_r2ToListen_cond hm hst ((hm.syn_recv_passive hst).2 (Or.inr hftw))
    hiss huna hdef hS.retrans_limits_wf hrec horig htr0 (clock ▸ TcpLayerTopTimersRtoRfc.deferred_origin_time_le htimes o ho)
    (hps.imp id (fun h0 => h0.trans hle)) hret hr2 armed
  have hsplit : entries inc.log ++ retAll t fresh =
      entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen := by
    unfold retAll retEntries timerCloseEntries; cases fresh <;> simp [List.append_assoc]
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ (Entry.negativeAdvice t ::
        (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2ToListen)) := by
    rw [← hsplit, TcpLayerTopDataRfc.proj_append, proj_retAll]
    refine validTraceUntimed_snoc_closed _ _ _ _ _ inc.proto _ .toListenTimeout htr0.2.2.2.2.1
      (fun ev hev => by
        obtain ⟨x, hx, hxt⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries inc.log) ev hev
        rw [← hxt]; exact htimes x hx)
      hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
      (fun hla _ => by have := (hm.state_sync hft).2.2.1; rw [hst] at this; rw [this] at hla; cases hla)
      (fun htw _ => by have := (hm.state_sync hft).1; rw [hst] at this; rw [this] at htw; cases htw)
      ⟨by rw [hm.phase_eq]; simp [rowPhase, hst], (hm.syn_recv_passive hst).2 (Or.inr hftw)⟩
  obtain ⟨htr', hno', hret', hact'⟩ := by
    have hr := deferred_r2_prefix_and_close_rfc _ _ _ _ _ _ (entries inc.log)
      inc.start.isReopened t fresh .r2ToListen (Or.inr rfl) o heo ho hprobeSome hr2Shape
      htr0 hm.no_pending_obl htimes hm.no_abort_call hvalid hcond
      (fun _ => by rw [hoseq]; exact deferred_r1_of_r2 hm hft hntw hiss huna hdef hrec horig htr0 hr2)
    simpa only [← hsplit] using hr
  obtain ⟨hokE, hclE, hfE⟩ := TcpLayerTopTimersTickReturnEnded.ended_record (config := config)
    (p := p) hR hnm hcs' (hRows.reopen_no_syn_data _ hnm) (hRows.listen_start_clean _ hnm)
    (hRows.all_syns_ws _ hnm inc hmem) hm.not_ended hlat hhost_t (retAll_close t fresh)
    (proj_retEntries t fresh) hnet htr' hno' hret' hact'
    (fun h0 => by
      rw [endInc_eq, TcpLayerTopTimersTickShared.nextStart_toListenTimeout_reopened
        (c := TcpLayerTopTimersTickReads.extendMany inc ((retEntries t fresh).map Ev.entry)) hreop] at h0
      cases h0)
  have hE := retAll_close t fresh
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
  obtain ⟨prs0, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
  have hupTw := slotUpdate_raise (laws := laws) (row1 := twOf rowI saved mask0) hmut
  have hrpr : ∀ x, x ∈ rowPendingReports (twOf rowI saved mask0) ↔
      x ∈ rowPendingReports row ∨ (fresh = true ∧ x = .excessiveRetransmission) := by
    have := TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 (A := rowI)
      (B := twOf rowI saved mask0) rfl
    rw [hfreshI] at this
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
    have hrpEq : rowPendingReports rowI = rowPendingReports row := by rw [hrI]; rfl
    rwa [hrpEq] at this
  have hpend : (twOf rowI saved mask0).reports.pending = true ↔
      rowPendingReports (twOf rowI saved mask0) ≠ [] := by
    refine TcpLayerTopTimersTickReturnEvents.pending_r1 (A := rowI) (B := twOf rowI saved mask0) rfl ?_
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
    simpa only [hrI, rowPendingReports] using hp2 at_ row hslot
  have hsv' := hsv
  unfold SavedTw ReopenBody at hsv'
  obtain ⟨s1, _, s3, _, _, _, _, hPendingOld, _, s10, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hphase, _, noAckNeeded, _, _, _, _, _, _, hsyns, savedPath, _, _, _, _, _, _, _, _, _, savedEnds, _⟩ := hsv'
  obtain ⟨netP, hnetP, hetu⟩ := s10
  have hnet_inc : network inc.pair = some netP := by rw [← s1]; exact hnetP
  have hJ : proj (entries prev.log.dropLast) = prev.proto.dropLast :=
    TcpLayerTopHandshakeSynRecvResumed.proj_entries_dropLast_rx prev.log y my hlastp
  have hnot_end_new : ended (resumedNext prev inc).proto = false :=
    TcpLayerTopHandshakeSynRecvResumed.resumedNext_not_ended prev inc y my hlastp s3
  have hfN : TcpLayerTopTimersTickFrameRe.IncFacts (resumedNext prev inc) := by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ hcar; cases hcar.1
    · intro hns; exact absurd hns (TcpLayerTopHandshakeConnRstRows.nextStart_ne_listen _ hnot_end_new)
    · intro hc
      rw [TcpLayerTopHandshakeSynRecvResumed.resumedNext_proto prev inc y my hlastp] at hc ⊢
      exact hsyns hc
  have hro0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]) := by
    have h0 := (hR.1 nm hnm).2.2.2.1; rw [hcs] at h0; exact h0
  have hTime : z.t = y.t := by
    obtain ⟨y', z', _, hy', _, hz', ht, _, _⟩ :=
      (incReopens_last_pair pre prev inc hro0 hreop netP hnetP).2.2.1
    have hy : prev.proto.getLast? = some (.received y) := by
      obtain ⟨before, hbefore⟩ := List.getLast?_eq_some_iff.mp hlastp
      change (proj (entries prev.log)).getLast? = _
      rw [hbefore, TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append]
      simp [entries, proj, Entry.event?]
    have hz : inc.proto = .received z :: proj (entries inc.own) := by
      change proj (entries (inc.carried ++ inc.own)) = _
      rw [TcpProtoSpec.HostCalls.Uniq.entries_append, TcpProtoSpec.HostCalls.Uniq.proj_append,
        hcarry, reopenCarried_proj]; rfl
    rw [hy] at hy'; cases hy'; rw [hz] at hz'; cases hz'; exact ht
  have hasOld : prev ∈ (pre ++ [prev]) ++ [inc] := by simp
  have hasCurrent : inc ∈ (pre ++ [prev]) ++ [inc] := by simp
  have hrec0 := hR.1 nm hnm; rw [hcs'] at hrec0
  obtain ⟨_, _, _, oldTrace⟩ := hrec0.2.2.2.2.2.2.2.2 prev hasOld
  obtain ⟨_, _, _, currentTrace⟩ := hrec0.2.2.2.2.2.2.2.2 inc hasCurrent
  have hEntryTime := resumedNext_entryTimes prev inc y z my hlastp
    (by rw [hcarry, reopenCarried_getLast]) hTime oldTrace.2.1 currentTrace.2.1
  obtain ⟨hokN, hdPending⟩ := incOk_resumedNext (tcpLocalConfigOf config.receive_bytes) key 0
    tcpEndpointConfig netP prev inc hnet_inc hetu hPendingOld hEntryTime
  have hv' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 inc.agreed
      (inc.proto ++ [.closed t .toListenTimeout]) := by
    obtain ⟨net1, hnet1, _, htr1⟩ := hokE
    change network inc.pair = some net1 at hnet1
    rw [hnet_inc] at hnet1; obtain rfl := Option.some.inj hnet1
    have h0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 inc.agreed
        (endInc inc (retEntries t fresh) t).proto := htr1.2.2.2.2.1
    rwa [proto_endInc inc t (proj_retEntries t fresh)] at h0
  have hvold : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 prev.agreed
      prev.proto.dropLast := by have h0 := hetu.2.2.2.2.1; rwa [hJ] at h0
  have hre := TcpLayerTopTimersTickReturnTwLog.tw_reopens (config := config) (t := t)
    (fresh := fresh) netP hro0 hreop (hm.syn_recv_not_resumed hst) hnetP hv' hvold
  have hfolN : Follows (((pre ++ [prev]).getLast?).map Inc.toConn)
      (endInc inc (retEntries t fresh) t).toConn (resumedNext prev inc).toConn := by
    rw [List.getLast?_concat]
    exact TcpLayerTopTimersTickReturnTwLog.follows_resumedNext_tick prev inc t fresh hreop
  have carriedProto : proj (entries (resumeCarried prev.log inc.own)) = prev.proto.dropLast := by
    have h0 := TcpLayerTopHandshakeSynRecvResumed.resumedNext_proto prev inc y my hlastp
    change proj (entries (resumeCarried prev.log inc.own ++ [])) = _ at h0
    rwa [List.append_nil] at h0
  have hnl : ∀ w0 ∈ (stateOf ((pre ++ [prev]) ++ [endInc inc (retEntries t fresh) t,
      resumedNext prev inc])
      (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length + (retEntries t fresh).length + 1)
      (awaitsAt nm (toHostLog l))).listening, ¬ otherListenerAt cs (toHostLog l) nm w0 := by
    intro w0 hw0; exfalso
    unfold stateOf at hw0; rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hw0
    simp [resumedNext, carriedProto, s3, hphase] at hw0
  have hne' : ended (proj (entries (inc.carried ++ inc.own))) = false := hm.not_ended
  have hph' : (phase inc.agreed (proj (entries (inc.carried ++ inc.own))) == .start) = false := by
    have h0 : phase inc.agreed (proj (entries (inc.carried ++ inc.own))) ≠ .start := hph; simpa using h0
  have htcb : ∀ q, q ∈ (stateOf ((pre ++ [prev]) ++ [endInc inc (retEntries t fresh) t,
      resumedNext prev inc])
      (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length + (retEntries t fresh).length + 1)
      (awaitsAt nm (toHostLog l))).tcbs →
      q ∈ (stateOf ((pre ++ [prev]) ++ [inc])
        (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length)
        (awaitsAt nm (toHostLog l))).tcbs := by
    intro q hq
    have hq' : q = inc.pair := by
      unfold stateOf at hq; rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hq
      simpa [resumedNext, carriedProto, s3, hphase] using hq
    unfold stateOf; rw [TcpLayerTopRecoverable.current_last]; simp [hne', hph', hq']
  have hR' := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate
    (c_new := resumedNext prev inc) hR hnm hcs' (hm.pair_eq hft) (retEntries t fresh) hhost_t
    (retEntries_time t fresh) (retEntries_quiet t fresh) rfl rfl hnot_end_new hfolN
    (fun h0 => by cases h0) (fun h0 => by cases h0) hnl htcb hokE hokN hre
  have hmI := TcpLayerTopTimersTickCalmIdle.rmi_idle_kept
    (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
    (Nat.le_refl _) (fun _ => Nat.le_trans b21 hle) hready.idle
  have hI : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ rowI :=
    TcpLayerTopTimersTickCalmIdle.slotInv_idle_kept
      (TcpLayerTopTimersTickCalmIdle.slotInv_owes_true
        (TcpLayerTopTimersTickNow.slotInv_now_bump hS hle (by show now.val ≤ s.clock.val; rw [hnow]))
        hft) hft rfl hready.idle
  have hsvI : SavedTw laws config key rowI inc prev saved := by
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
    rw [hrI]
    exact TcpLayerTopTimersTickSlot.reopenBody_now_mono hsv hle
  have hprev_mem : prev ∈ cs nm := by rw [hcs]; simp
  have hpt := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm prev hprev_mem
  have hrowINow : rowI.now = now := by obtain ⟨_, _, _, _, _, _, rfl⟩ := idleKept_eq hready.idle; rfl
  have hrx_t : ∀ r ∈ rxs prev.proto.dropLast, r.t ≤ rowI.now.val := by
    intro r hr
    have hev := TcpLayerTopHandshakeStatusSet.mem_rxs_event hr
    obtain ⟨e0, he0, he0t⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries prev.log) _
      (List.dropLast_subset _ hev)
    have h0 := hpt e0 he0; change e0.time = r.t at he0t; rw [hrowINow]; omega
  have hka_t : ∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 → t0 ≤ rowI.now.val := by
    intro t0 ht0
    obtain ⟨x0, hx0, hxt⟩ := TcpLayerTopHandshakeStatusSet.lastKeepAliveTime_mem ht0
    obtain ⟨e0, he0, he0t⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries prev.log) _
      (List.dropLast_subset _ hx0)
    have h0 := hpt e0 he0; change e0.time = x0.t at he0t; rw [hrowINow]; omega
  have hnames' : nm ∈ names (toHostLog (l ++ retEvs at_ row now fresh)) := by
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ hnm
  have hstI : rowI.state = .SynReceived := (idleKept_fields hready.idle).state.trans hst
  have hm' := TcpLayerTopTimersTickReturnTwSlot.restored_match
    (l' := l ++ retEvs at_ row now fresh) saved mask0 hsvI hmI hstI y my hlastp ⟨z, my, hcarry⟩
    hdPending hnames' savedPath hrx_t hka_t
  let endedRecord := endInc inc (retEntries t fresh) t
  let records := csEnd cs nm (pre ++ [prev]) endedRecord [resumedNext prev inc]
  let suffix := retEvs at_ row now fresh
  have hlastN : (records nm).getLast? = some (resumedNext prev inc) := by simp [records, csEnd]
  have htwGen : (twOf rowI saved mask0).generation = row.generation := by
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; rfl
  have htwBound : (twOf rowI saved mask0).bound = row.bound := by
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; rfl
  have htwReset : (twOf rowI saved mask0).reset = row.reset := by
    obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; rfl
  have framed := TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records
    (cs' := records) (ie := endedRecord) (cn := resumedNext prev inc)
    (hdtw := fun _ _ hb => hlive0 hb) hRel hR hRows oldNotBefore oldDue
    hslot hupTw raiseFlags_ro raiseFlags_ao htwGen savedEnds htwBound htwReset hst
    (Or.inr (Or.inl rfl)) (fun h0 => by cases h0)
    (fun _ hb => by
      have hb' : (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := hmask0' hb
      obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle
      simpa only [hrI] using hb')
    hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close hE) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared_of_close hE) hxopen
    (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
    (TcpLayerTopTimersTickReturnEvents.retEvs_prs hrpr) hpend (by
      refine ⟨by rw [toHostLog_append, hhost]; exact hR',
        fun n hn => by change (if n = nm then _ else cs n) = cs n; exact ite_eq_right hn,
        fun c hc => ?_, hfE, hfN, ?_, hclE, fun _ => hm', fun h0 => by cases h0⟩
      · have hc' : c ∈ (pre ++ [prev]) ++ [endedRecord, resumedNext prev inc] := by
          simpa [records, endedRecord, csEnd, nm] using hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with hc | rfl | rfl
        · left; rw [hcs', List.dropLast_concat]; simpa using hc
        · right; left; rfl
        · right; right; rfl
      · have hIdI : slotRecordId at_ rowI = nm := by
          obtain ⟨_, _, _, _, _, _, hrI⟩ := idleKept_eq hready.idle; rw [hrI]; rfl
        exact TcpLayerTopTimersTickReturnTwSlot.slotInv_restored hI hstI hsvI y my hlastp
          hnoProbe hmask0' restoredMask0 (by change rowI.now.val ≤ s.clock.val; rw [hrowINow, hnow])
          (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
          (fun h0 => by simp [raiseFlags, twOf, TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow] at h0)
          (by rw [hIdI]; exact hlastN) (by rw [hIdI]; exact hm'))
  have postReads := framed.2.1
  have postRows := framed.2.2.1
  have otherRecords := framed.2.2.2.2.2
  have namesKept : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
    intro n named
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
    rcases named with old | added
    · exact old
    · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added; exact hm.in_names
  have temporalTw : OnTime (tcpHostForm config.receive_bytes key) l suffix t t := by
    intro recoverable
    have clockBound : s.clock.val ≤ t := by rw [hnow]
    obtain ⟨oldDeadlines, _, oldFresh⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
        hRel.clock_inv hR hRows clockBound recoverable
    have oldActive : ActiveRowInc mem laws s cs l at_ row inc :=
      ⟨hslot, ne_closed_of_ft hft, hlast, hm⟩
    have endProto : endedRecord.proto = inc.proto ++ [.closed t .toListenTimeout] :=
      proto_endInc inc t (proj_retEntries t fresh)
    have timedEnded : AckDeadlinesOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto := by
      change AckDeadlinesOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto
      rw [endProto]
      apply TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t
        (oldDeadlines nm hm.in_names inc hmem) (oldFresh at_ row inc oldActive)
      · intro e member rx eq; obtain rfl := List.mem_singleton.mp member; cases eq
      · intro e member; obtain rfl := List.mem_singleton.mp member; rfl
      · simp
      · rw [← endProto]; exact hclE.1
    have prevMember : prev ∈ cs nm := by rw [hcs]; simp
    have prevAck := oldDeadlines nm hm.in_names prev prevMember
    have resumedTimed := TcpLayerTopHandshakeSynRecvEndNextCases.resumedNext_ack
      (l' := l ++ suffix) (t := t)
      prev inc y my hlastp (fun _ member => List.mem_append_left _ member) prevAck noAckNeeded
    refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hR hRows framed.1.clock_inv framed.1.host_queue postReads postRows
      (fun e member => List.mem_append_left _ member) hlat.le ?_ ?_ ?_
      framed.1.kept.allowed.2.2.2.2.1
    · rw [← framed.1.clock_inv.clock_eq]; exact clockBound
    · intro j actual current active
      rcases (slot_cases hupTw hslot j actual).mp active.1 with ⟨rfl, rfl⟩ | ⟨other, _⟩
      · right
        have hid : slotRecordId j (twOf rowI saved mask0) = nm := by
          unfold slotRecordId tcpNameId; rw [htwGen]; rfl
        have hcur : current = resumedNext prev inc := by
          have hl := active.2.2.1
          rw [hid, hlastN] at hl
          exact (Option.some.inj hl).symm
        subst current
        rw [hid]
        exact resumedTimed
      · left
        have different : slotRecordId j actual ≠ nm :=
          fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
        exact ⟨otherRecords _ different, namesKept _ active.2.2.2.in_names⟩
    · intro n named current member notOwned
      have ended := (postRows.closed_inc_ended n named current member notOwned).1
      have oldNotOwned : ¬ ActiveRowOwns mem laws s l n current := by
        rintro ⟨j, actual, _, _, _, matched⟩; rw [matched.not_ended] at ended; cases ended
      by_cases same : n = nm
      · subst n
        have casesCurrent : current ∈ (pre ++ [prev]) ++ [endedRecord, resumedNext prev inc] := by
          simpa only [records, csEnd, ↓reduceIte] using member
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at casesCurrent
        rcases casesCurrent with (old | rfl) | rfl | rfl
        · left; exact ⟨hm.in_names, by rw [hcs]; simp [old], oldNotOwned⟩
        · left; exact ⟨hm.in_names, by rw [hcs]; simp, oldNotOwned⟩
        · right; exact timedEnded
        · rw [hnot_end_new] at ended; cases ended
      · left; exact ⟨namesKept n named, by rw [← otherRecords n same]; exact member, oldNotOwned⟩
  have hat1 := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
  have hown1 : ∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e :=
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TickRun; rw [ite_eq_left (Or.inl hwake), output_tick_bumped]; exact hrun
  have hframe := tick_frame_of_run (laws := laws) hslot hmut hTR htick
  rw [tick_row_for_take_spec mem s at_ now row row1 back hmut hTR] at htick
  obtain ⟨b4', htwDue', htwIff⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (twOf rowI saved mask0) now
  obtain rfl : b4 = b4' := Bool.eq_iff_iff.mpr (htwIffS.trans (hTwDue0.symm.trans htwIff.symm))
  by_cases hd : TwDue (twOf rowI saved mask0) now
  · have hcl1 := hcl0 (htwIff.mpr hd)
    obtain ⟨rs, row'', _, hcl', hrow'', _, _, _, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask0 with
        reports := { (twOf rowI saved mask0).reports with
          close := conn.CloseReport.Normal, pending := true } }
    rw [hcl1] at hcl'
    obtain rfl := ok_inj hcl'
    have htail := tick_tail_stopped (row2 := rowRto)
      (by rw [hrow'']; exact TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.1)
      (by rw [hrow'']; exact TcpLayerTopTimersTickCloseSlot.timers_none.2.1)
      (by
        rw [hrow'']
        change conn.Timers.NONE.wake.val = min conn.Timers.NONE.retransmit.val
          (min conn.Timers.NONE.ack.val (min conn.Timers.NONE.time_wait.val
            (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val)))
        simp only [TcpLayerTopTimersTickCloseSlot.timers_none.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.2.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.1,
          TcpLayerTopTimersTickCloseSlot.timers_none.2.2.2.2.2, Nat.min_self])
      hack hpers hw
    rw [htail] at hafter
    subst row1
    have hstClosed : rowRto.state = .Closed := by rw [hrow'']
    have hbtl : backToListen row.state rowRto.state = false := by rw [hst, hstClosed]; rfl
    simp only [hbtl, Bool.false_eq_true, ↓reduceIte] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hslot1 : SlotSome mem (raiseFlags (twOf rowI saved mask0)
        { s with rows := back (some (twOf rowI saved mask0)) }) at_ (twOf rowI saved mask0) :=
      (slot_cases hupTw hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨o, back1, hrd1, hmut1⟩ := laws.rows.1
      (raiseFlags (twOf rowI saved mask0) { s with rows := back (some (twOf rowI saved mask0)) }).rows at_
    obtain rfl : o = some (twOf rowI saved mask0) := ok_inj (hrd1.symm.trans hupTw.at_row)
    have hS1 := slotInv_of_invs framed.1.clock_inv framed.1.host_queue postRows
      framed.2.2.2.1 framed.2.2.2.2.1 hslot1
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := tick_premises hS1 trivial
    obtain ⟨row', htick', _, htwb, _⟩ := TcpLayerTopTimersTickRto.output_tick_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (twOf rowI saved mask0) now q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
    have hite : (if (twOf rowI saved mask0).now.val < now.val then now
        else (twOf rowI saved mask0).now) = (twOf rowI saved mask0).now := by
      change (if rowI.now.val < now.val then now else rowI.now) = rowI.now
      rw [hrowINow]; exact ite_self now
    have he := htwb hd
    rw [hite] at he
    obtain rfl : rowRto = row' := ok_inj (hcl1.symm.trans he)
    have hrun1 : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { twOf rowI saved mask0 with
          now := if now > (twOf rowI saved mask0).now then now else (twOf rowI saved mask0).now }
        now = ok rowRto := by rw [output_tick_bumped]; exact htick'
    obtain ⟨es2, hrel2, hat2, hown2, _, _, _, _, cs2, hR2', hRows2, hnb2, hdue2, other2, timing2⟩ :=
      TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing framed.1 postReads postRows
        framed.2.2.2.1 framed.2.2.2.2.1 hnow hslot1 hmut1 hrun1 hd
    have hpend1 : rowRto.reports.pending = true := by rw [hrow'']
    have hadv1 : rowRto.retrans.negative_advice_owed = true := by rw [hrow'']
    have hupA := slotUpdate_raise (laws := laws) (row1 := rowRto) hmut1
    have hslotA := (slot_cases hupA hslot1 at_ rowRto).2 (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨hcntB, hreadB⟩ := laws.rows.2.1 s.rows at_ row back hmut rowRto
    obtain ⟨hcntA, hreadA⟩ := laws.rows.2.1 _ at_ _ back1 hmut1 rowRto
    have hupAB : SlotUpdate mem
        (raiseFlags rowRto { raiseFlags (twOf rowI saved mask0)
          { s with rows := back (some (twOf rowI saved mask0)) } with rows := back1 (some rowRto) })
        (raiseFlags rowRto { s with rows := back (some rowRto) }) at_ rowRto :=
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
        deferred_mask := rfl, deferred_at := rfl,
        count := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some rowRto)) =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back1 (some rowRto))
          rw [hcntB, hcntA]; exact hupTw.count.symm
        other := fun j hj => by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some rowRto)) j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back1 (some rowRto)) j
          rw [hreadB j, hreadA j]; simp only [hj, ↓reduceIte]; exact (hupTw.other j hj).symm
        at_row := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some rowRto)) at_ = _
          rw [hreadB at_]; simp }
    have hroB : (raiseFlags rowRto ({ s with rows := back (some rowRto) } :
        Tcp M Bf Rn Rw Ow)).reports_owed = true := by simp only [raiseFlags, hpend1, Bool.true_or]
    have haoB : (raiseFlags rowRto ({ s with rows := back (some rowRto) } :
        Tcp M Bf Rn Rw Ow)).advice_owed = true := by simp only [raiseFlags, hadv1, Bool.true_or]
    have framed3 := rel_of_slot_update_with_records hrel2 hR2' hRows2 hnb2 hdue2 hslotA hupAB
      (fun _ => hroB) (fun _ => haoB) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ h0 => h0)
      (fun hS0 => slotInv_host hS0 rfl (fun _ => hroB) (fun _ => haoB))
    have hupFin := slotUpdate_raise (laws := laws) (row1 := rowRto) hmut
    have hslotFin := (slot_cases hupFin hslot at_ rowRto).2 (Or.inl ⟨rfl, rfl⟩)
    have hatBoth : (tcpHostForm config.receive_bytes key).At now.val (suffix ++ es2) := fun e he =>
      (List.mem_append.mp he).elim (hat1 e) (hat2 e)
    have hownBoth : ∀ e ∈ suffix ++ es2, (tcpHostForm config.receive_bytes key).Own e := fun e he =>
      (List.mem_append.mp he).elim (hown1 e) (hown2 e)
    have hrelFin : TcpTopRel mem laws config key
        (raiseFlags rowRto { s with rows := back (some rowRto) }) (l ++ (suffix ++ es2)) h := by
      rw [← List.append_assoc]; exact framed3.1
    have keep := keep_pair_of_gone (closed := stateClosed rowRto.state) hslot
      ⟨suffix ++ es2, hrelFin, hatBoth, hownBoth, hframe, fun hn _ => (hn hwake).elim,
        rowRto, hslotFin, ⟨fun _ => hstClosed, fun _ => by rw [hstClosed]; rfl⟩, Or.inr (Or.inl hstClosed)⟩
      ⟨suffix ++ es2, hrelFin, hatBoth, hownBoth, cs2,
      by simpa only [List.append_assoc] using hR2',
      by simpa only [List.append_assoc] using framed3.2.1,
      by simpa only [List.append_assoc] using framed3.2.2.1,
      by simpa only [List.append_assoc] using framed3.2.2.2,
      fun n hne => (other2 n (by
        have hid : slotRecordId at_ (twOf rowI saved mask0) = nm := by
          unfold slotRecordId tcpNameId; rw [htwGen]; rfl
        rwa [hid])).trans (otherRecords n hne),
      fun rec => by simpa only [List.append_assoc] using timing2 (temporalTw rec)⟩
      (fun r hr => by rw [slot_eq hr hslotFin, hstClosed]; exact id)
    exact ⟨keep.1, keep.2, by
      rw [(stateClosed_iff _).mpr hstClosed]
      exact .closed hslotFin hstClosed⟩
  · have hkeepEq : rowRto = twOf rowI saved mask0 :=
      hkeep0 (Bool.eq_false_iff.mpr (fun ht => hd (htwIff.mp ht)))
    subst rowRto
    have htwTimers : (twOf rowI saved mask0).timers.ack = seq.FAR ∧
        (twOf rowI saved mask0).timers.persist = seq.FAR ∧
        (twOf rowI saved mask0).timers.wake.val = min (twOf rowI saved mask0).timers.retransmit.val
          (min (twOf rowI saved mask0).timers.ack.val
            (min (twOf rowI saved mask0).timers.time_wait.val
              (min (twOf rowI saved mask0).timers.persist.val
                (twOf rowI saved mask0).timers.idle.val))) := by
      have hNONE := TcpLayerTopTimersTickCloseSlot.timers_none
      refine ⟨hNONE.2.2.2.1, hNONE.2.1, ?_⟩
      change saved.timers.time_wait.val = min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val (min saved.timers.time_wait.val
          (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val)))
      simp only [hNONE.1, hNONE.2.1, hNONE.2.2.1, hNONE.2.2.2.1, hNONE.2.2.2.2.1, hNONE.2.2.2.2.2]
      have bound := TcpLayerTopTimersTickRow.u64_val_le_far saved.timers.time_wait
      rw [Nat.min_self, Nat.min_eq_left bound, Nat.min_eq_right bound, Nat.min_eq_right bound]
    have htail := tick_tail_stopped htwTimers.1 htwTimers.2.1 htwTimers.2.2 hack hpers hw
    rw [htail] at hafter
    subst row1
    have hbtl : backToListen row.state (twOf rowI saved mask0).state = false := by rw [hst]; rfl
    simp only [hbtl, Bool.false_eq_true, ↓reduceIte] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hslot' : SlotSome mem (raiseFlags (twOf rowI saved mask0)
        { s with rows := back (some (twOf rowI saved mask0)) }) at_ (twOf rowI saved mask0) :=
      (slot_cases hupTw hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩)
    have hout : TickRowOut mem laws config key s l h at_ row now false
        (raiseFlags (twOf rowI saved mask0) { s with rows := back (some (twOf rowI saved mask0)) }) :=
      ⟨suffix, framed.1, hat1, hown1, hframe, fun hn _ => (hn hwake).elim,
        twOf rowI saved mask0, hslot', ⟨(fun h0 => by cases h0), (fun h0 => by cases h0)⟩,
        Or.inr (Or.inr ⟨hst, Or.inr rfl⟩)⟩
    have hidTw : slotRecordId at_ (twOf rowI saved mask0) = nm := by
      unfold slotRecordId tcpNameId; rw [htwGen]; rfl
    have quietTw : TcpLayerTopCloseSpec.isTimeWaitDue (twOf rowI saved mask0) now = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨state, due⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff _ _).mp yes
      exact hd ⟨state, due.imp (fun h => ⟨h.2, h.1⟩) id⟩
    have installed : DeferredR2Installed mem _ at_ row now false :=
      .timeWait hslot' rfl hrowINow quietTw
        TcpLayerTopTimersTickCloseSlot.timers_none.1 rfl savedEnds
        (fun h => hd ⟨rfl, Or.inl h⟩) (fun h => hd ⟨rfl, Or.inr h⟩)
    refine ⟨hout, ?_, installed⟩
    refine ⟨suffix, framed.1, hat1, hown1, records, postReads, postRows,
      framed.2.2.2.1, framed.2.2.2.2.1, otherRecords, temporalTw, fun hold => ?_⟩
    refine TcpLayerTopRowsInvPlusReturns.recordsInv_out_tw hold hslot hout otherRecords ?_ ?_
    · intro r hr
      rw [slot_eq hr hslot']
      refine Or.inr ⟨rfl, pre, prev, inc, by rw [hcs']; simp, ?_⟩
      rw [hidTw]
      exact hlastN
    · intro r pre' prev' inc' hr _ hL _ savedEst
      rw [slot_eq hr hslot']
      exact TcpLayerTopRowsInvPlusReturns.rowRecords_restored_of_rows hRows hslot hst hftw savedRead
        hL savedEst (by change row.now.val ≤ ready.now.val; rw [rr.now]; exact hle) hselfR0 hmaskLim0

end UnifiedBranches

end TcpLayerTopTimersTickDeferredReceipt
