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
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Probe
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.R2.Abort
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Return.Listen
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Shape
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Probe.Timed
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersTickDeferredReceipt: the ready receipt and the exported unheld and heldExpiry receipts -/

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
open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail tick_ack_cases)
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
open TcpLayerTopTimersTickProbe (ProbeStep)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue
  backoffKept backoff_log_kept listen_sync_backoff ack_timer_unacked_backoff
  karn_sync_backoff)
open TcpLayerTopTimersTickRelOut (TickRowOut tick_row_out_of_due
  tickFrame_of_slotUpdate slotSome_of_slotUpdate stateClosed_iff)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickDeferredReceipt

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section UnifiedBranches

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- At R2 the row closes or listens again, with no timer set. -/
theorem deferred_r2_persist_off {config : RowPlaces} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk now : U64} {ro ao : Bool} {i : Usize} {row rowI ready rowRto : conn.Conn Bf Rn}
    (inv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) (prepared : DeferredReady row rowI ready now)
    (run : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    (hit : RtoR2Hit row now) : rowRto.timers.persist = seq.FAR := by
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9⟩ := ready_retransmit_premises inv four prepared
  obtain ⟨out, evaluated, ends, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready now p2 p3 p4 p5 p6 p7 p8 p9
  obtain rfl : rowRto = out := ok_inj (run.symm.trans evaluated)
  have ends := ends ((r2Hit_ready_iff prepared).mpr hit)
  by_cases returns : ready.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen ready = true
  · exact TcpEffect.passive_back_to_listen_persist_off (ends.1 returns)
  · obtain ⟨_, _, closed⟩ := ends.2 returns
    rw [closed]
    simp only [conn.Timers.NONE_eq]

/-- Unified dispatcher over the 4 branches of `retransmit_timeout` on a waiting deferred
first handoff (shared by `unheld` and `heldExpiry`). -/
private theorem deferred_ready_receipt
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto main row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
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
    (idle : IdleNoClose row now)
    (hready : DeferredReady row rowI ready now)
    (hrto : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready now = ok rowRto)
    {ack : Bool} {ackAt persist wake : U64}
    (hack : if rowRto.timers.ack.val ≤ now.val ∧ rowRto.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped rowRto ∨ persist = rowRto.timers.persist)
    (hw : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hmain : main = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (hstep : ProbeStep mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (rowRto.timers.persist.val ≤ now.val ∧ rowRto.timers.persist.val < seq.FAR.val)
      main now row1)
    (hinputs : DeferredHostInputs mem s cs)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
    TickRowRecordsKeep laws config key cookieKey deviceMtu s s' cs l h at_ row now ∧
    (RtoR2Hit row now → DeferredR2Installed mem s' at_ row now closed) := by
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows.1 oldNotBefore oldDue hslot
  by_cases hr2 : RtoR2Hit row now
  · obtain rfl := hstep.eq_main_of_not_due (fun due => by
      rw [deferred_r2_persist_off hS hft hready hrto hr2] at due
      exact Nat.lt_irrefl _ due.2)
    have keeps : TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
        TickRowRecordsKeep laws config key cookieKey deviceMtu s s' cs l h at_ row now ∧
        DeferredR2Installed mem s' at_ row now closed := by
      by_cases returning : row.state = .SynReceived ∧
          TcpLayerReturnsToListen.returnsToListen row = true
      · exact deferred_return_listen_branch hRel hR hRows.1 oldNotBefore oldDue hnow hslot hmut
          returning.1 returning.2 huna hdef hwake hret hretFar hrun idle hready hrto hack (hpers.imp_left And.left) hw hmain hr2
          hinputs htick
      · exact deferred_r2_abort_branch hRel hR hRows.1 oldNotBefore oldDue hnow hslot hmut hft hntw
          huna hdef hwake hret hretFar hrun idle hready hrto hack (hpers.imp_left And.left) hw hmain hr2
          returning hinputs htick
    exact ⟨keeps.1, keeps.2.1, fun _ => keeps.2.2⟩
  · subst hmain
    obtain ⟨persist, wake, due, persists, wakes, past, step⟩ := hstep.with_persist hpers hw
    obtain ⟨es, records, rel, atNow, own, reads, rows, notBefore, due, off, timed, logged, state, gen, ready⟩ :=
      deferred_backoff_branch hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft hntw huna hdef hret hretFar idle
        hready hrto hack persists wakes rfl past hr2 hinputs
    obtain ⟨probes, records', rel', atNow', own', timed', reads', rows', notBefore', due', off', _⟩ :=
      TcpLayerTopRowsInvPlusPrepare.probe_after_main_plus hR hRows (fun _ => .of_slot hS hft idle.1 idle.2.1) logged
        gen state hmut hslot hnow atNow own timed rel reads rows notBefore due step
        fun probing _ => ready probing
    have run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
      rw [TickRun, ite_eq_left (Or.inl hwake), output_tick_bumped]; exact hrun
    refine ⟨tick_row_out_of_due hslot hmut (.inl hwake) run (step.state.imp (·.trans state) id)
      ⟨_, rel', atNow', own_of_timerMade own'⟩ htick, ?_, fun reached => (hr2 reached).elim⟩
    rw [tick_row_for_take_spec mem s at_ now row row1 back hmut run] at htick
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have current := slotSome_of_slotUpdate (slotUpdate_raise (laws := laws) (row1 := row1) hmut) hslot
    exact ⟨_, .of_stayed current (ne_listen_of_ft hft) (step.state.imp (·.trans state) id),
      rel', atNow', own', records', reads', rows'.1, notBefore', due', fun n other => (off' n
      (TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen ▸ other)).trans (off n other), timed', fun _ => rows'.2⟩

end UnifiedBranches

/-! ## Section 4: Exported `unheld` and `heldExpiry` receipts -/

section ExportedReceipts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Waiting deferred unheld receipt (`TickDeferredDue`).**
The `unheld` branch, for any row satisfying `RowRecovery`
and `DeferredOriginFacts` across the current `retransmit_timeout` outcomes (return to `LISTEN`, R2 abort close, and `backoff_waiting_first`). -/
theorem tick_deferred_unheld_receipt_with_r2
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickDeferredDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key cookieKey deviceMtu s s' cs l h i r s.clock ∧
    (RtoR2Hit r s.clock → DeferredR2Installed mem s' i r s.clock closed) ∧
    r.retrans.first_handoff = .Deferred := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows.1 notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.wake_due)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  obtain ⟨hft, hntw, huna, rowI, ready, rowRto, main, ack, ackAt, persist, wake,
    hready, hrto, hack, hpers, hw, hmain, hstep⟩ :=
    tick_deferred_unheld_shape inv rfl guard run
  have hF := inv.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, _, _⟩ := hF hft
  obtain ⟨_, horig⟩ := inputs i r present inc hlast
  have hretNeFar : r.timers.retransmit ≠ seq.FAR := fun h0 => by
    have hlt := guard.retransmit_due.2
    rw [h0] at hlt; exact Nat.lt_irrefl _ hlt
  have hdef : r.retrans.first_handoff = .Deferred :=
    horig.1.unheld_deferred hft huna hretNeFar guard.timer_unheld
  obtain ⟨out, keep, installed⟩ :=
    deferred_ready_receipt rel reads rows notBefore dueBefore rfl present mutable hft hntw
      huna hdef guard.wake_due guard.retransmit_due.1 guard.retransmit_due.2 run guard.idle_kept hready hrto hack hpers hw hmain hstep
      inputs tick
  exact ⟨out, keep, installed, hdef⟩

/-- **Waiting deferred ECN-hold-release expiry receipt (`TickHeldDeferred ∧ DeferredDeadlineDue`).**
The `heldExpiry` branch, for any row satisfying `RowRecovery`
and `DeferredOriginFacts` across all four `retransmit_timeout` outcomes. -/
theorem tick_deferred_heldExpiry_receipt_with_r2
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i r) (guard : TickHeldDeferred r s.clock ∧ DeferredDeadlineDue r s.clock)
    (inputs : DeferredHostInputs mem s cs)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h i r s.clock closed s' ∧
    TickRowRecordsKeep laws config key cookieKey deviceMtu s s' cs l h i r s.clock ∧
    (RtoR2Hit r s.clock → DeferredR2Installed mem s' i r s.clock closed) := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows.1 notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.1.1.wake_due)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  obtain ⟨hft, hntw, huna, rowI, ready, rowRto, main, ack, ackAt, persist, wake,
    hready, hrto, hack, hpers, hw, hmain, hstep⟩ :=
    tick_deferred_heldExpiry_shape inv rfl guard run
  exact deferred_ready_receipt rel reads rows notBefore dueBefore rfl present mutable hft hntw
    huna guard.1.2 guard.1.1.wake_due guard.1.1.retransmit_due.1 guard.1.1.retransmit_due.2 run
    guard.1.1.idle_kept hready hrto hack hpers
    hw hmain hstep inputs tick

end ExportedReceipts

#print axioms tick_deferred_unheld_receipt_with_r2

#print axioms tick_deferred_heldExpiry_receipt_with_r2

end TcpLayerTopTimersTickDeferredReceipt
