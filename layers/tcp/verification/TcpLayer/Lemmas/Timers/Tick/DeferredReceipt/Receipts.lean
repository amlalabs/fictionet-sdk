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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2.Abort
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Return.Listen
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Return.Tw
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Shape
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.ArrivalDueTickRecords
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # TcpLayerTopTimersTickDeferredReceipt: the ready receipt and the exported unheld, heldExpiry and TickDeferredReceipt constructors -/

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
open TcpLayerTopTimersTickRtoOk (TickRowRecordsAfter TickRowRecords TickDeferredDue
  TickHeldDeferred DeferredDeadlineDue SelectedTickReceipt TickDeferredReceipt
  backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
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

/-- Unified dispatcher over the 4 branches of `retransmit_timeout` on a waiting deferred
first handoff (shared by `unheld` and `heldExpiry`). -/
private theorem deferred_ready_receipt
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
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
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
    (RtoR2Hit row now → DeferredR2Installed mem s' at_ row now closed) := by
  by_cases hr2 : RtoR2Hit row now
  · have keeps : TickRowOut mem laws config key s l h at_ row now closed s' ∧
        TickRowRecordsKeep laws config key s s' cs l h at_ row now ∧
        DeferredR2Installed mem s' at_ row now closed := by
      by_cases hsr : row.state = .SynReceived
      · by_cases htw : row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true
        · exact deferred_return_tw_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hsr
            htw.1 htw.2 huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2 hinputs
            htick
        · by_cases hpass : row.opened = conn.Opened.Passive
          · exact deferred_return_listen_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut
              hsr hpass htw huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2
              hinputs htick
          · exact deferred_r2_abort_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft hntw
              huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2
              (fun ⟨_, h0⟩ => h0.elim htw hpass) hinputs htick
      · exact deferred_r2_abort_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft hntw
          huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2
          (fun ⟨h0, _⟩ => hsr h0) hinputs htick
    exact ⟨keeps.1, keeps.2.1, fun _ => keeps.2.2⟩
  · have keeps := deferred_backoff_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft hntw
      huna hdef hwake hret hretFar hrun hready hrto hack hpers hw hafter hr2 hinputs htick
    exact ⟨keeps.1, keeps.2, fun reached => (hr2 reached).elim⟩

end UnifiedBranches

/-! ## Section 4: Exported `unheld`, `heldExpiry`, and `TickDeferredReceipt` constructors -/

section ExportedReceipts

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Waiting deferred unheld receipt (`TickDeferredDue`).**
Closes the `unheld` branch of `TickDeferredReceipt` for any row satisfying `RowRecovery`
and `DeferredOriginFacts` across all four `retransmit_timeout` outcomes (return to `TIME-WAIT`,
return to `LISTEN`, R2 abort close, and `backoff_waiting_first`). -/
theorem tick_deferred_unheld_receipt_with_r2
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickDeferredDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h i r s.clock ∧
    (RtoR2Hit r s.clock → DeferredR2Installed mem s' i r s.clock closed) ∧
    r.retrans.first_handoff = .Deferred := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.2.1)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  obtain ⟨hft, hntw, huna, rowI, ready, rowRto, ack, ackAt, persist, wake,
    hready, hrto, hack, hpers, hw, hafter⟩ :=
    tick_deferred_unheld_shape inv rfl guard run
  have hF := inv.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, _, _⟩ := hF hft
  obtain ⟨_, horig⟩ := inputs i r present inc hlast
  have hretNeFar : r.timers.retransmit ≠ seq.FAR := fun h0 => by
    have hlt := guard.2.2.2.1.2
    rw [h0] at hlt; exact Nat.lt_irrefl _ hlt
  have hdef : r.retrans.first_handoff = .Deferred :=
    horig.unheld_deferred hft huna hretNeFar guard.2.2.2.2.2
  obtain ⟨out, keep, installed⟩ :=
    deferred_ready_receipt rel reads rows notBefore dueBefore rfl present mutable hft hntw
      huna hdef guard.2.1 guard.2.2.2.1.1 guard.2.2.2.1.2 run hready hrto hack hpers hw hafter
      inputs tick
  exact ⟨out, keep, installed, hdef⟩

theorem tick_deferred_unheld_receipt
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickDeferredDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h i r s.clock := by
  obtain ⟨out, keep, _⟩ :=
    tick_deferred_unheld_receipt_with_r2 rel reads rows notBefore dueBefore present guard inputs tick
  exact ⟨out, keep⟩

/-- **Waiting deferred ECN-hold-release expiry receipt (`TickHeldDeferred ∧ DeferredDeadlineDue`).**
Closes the `heldExpiry` branch of `TickDeferredReceipt` for any row satisfying `RowRecovery`
and `DeferredOriginFacts` across all four `retransmit_timeout` outcomes. -/
theorem tick_deferred_heldExpiry_receipt_with_r2
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickHeldDeferred r s.clock ∧ DeferredDeadlineDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h i r s.clock ∧
    (RtoR2Hit r s.clock → DeferredR2Installed mem s' i r s.clock closed) := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.1.1.2.1)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  obtain ⟨hft, hntw, huna, rowI, ready, rowRto, ack, ackAt, persist, wake,
    hready, hrto, hack, hpers, hw, hafter⟩ :=
    tick_deferred_heldExpiry_shape inv rfl guard run
  exact deferred_ready_receipt rel reads rows notBefore dueBefore rfl present mutable hft hntw
    huna guard.1.2 guard.1.1.2.1 guard.1.1.2.2.2.1.1 guard.1.1.2.2.2.1.2 run hready hrto hack hpers
    hw hafter inputs tick

theorem tick_deferred_heldExpiry_receipt
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickHeldDeferred r s.clock ∧ DeferredDeadlineDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key s s' cs l h i r s.clock := by
  obtain ⟨out, keep, _⟩ :=
    tick_deferred_heldExpiry_receipt_with_r2 rel reads rows notBefore dueBefore present guard inputs tick
  exact ⟨out, keep⟩

/-- Assembles `TickDeferredReceipt` from per-host deferred-origin inputs (`RowRecovery` +
`DeferredOriginFacts`) and the `heldFuture` pacing-release branch. -/
theorem tickDeferredReceipt_of_inputs
    (inputs : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
      (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      DeferredHostInputs mem s cs)
    (heldFuture : SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es)) :
    TickDeferredReceipt laws config key where
  unheld s _s' cs l h _i _r _closed rel reads rows nb due present guard tick :=
    let r := tick_deferred_unheld_receipt rel reads rows nb due present guard
      (inputs s cs l h rel reads rows nb due) tick
    ⟨r.1, r.2.records⟩
  heldFuture := heldFuture
  heldExpiry s _s' cs l h _i _r _closed rel reads rows nb due present guard tick :=
    let r := tick_deferred_heldExpiry_receipt rel reads rows nb due present guard
      (inputs s cs l h rel reads rows nb due) tick
    ⟨r.1, r.2.records⟩

end ExportedReceipts

#print axioms tick_deferred_unheld_receipt

#print axioms tick_deferred_heldExpiry_receipt

#print axioms tickDeferredReceipt_of_inputs

end TcpLayerTopTimersTickDeferredReceipt
