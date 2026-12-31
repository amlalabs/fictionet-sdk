import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Probe
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.Main
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.Rel
import TcpLayer.Lemmas.Timers.Tick.Rel.Bumped

/-! # The row tick that releases an ECN hold before the first segment went -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Record the pacing expiry without recording a retransmission timeout. -/
theorem heldFuturePlus :
    SelectedTickReceiptPlus (mem := mem) laws config key cookieKey deviceMtu
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now) := by
  intro s s' cs l h i r closed rel reads rows notBefore dueBefore present guard tick
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.1.1.wake_due)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r s.clock).trans run
  have live := inv.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, last, _, _⟩ :=
    live four
  have notTimeWait := TcpLayerTopTimersTickHeldFuture.no_timeWait_of_rowReads_deferred
    (rows.reads present last) guard.1.2
  obtain ⟨main, released, probe, ready⟩ := TcpLayerTopTimersTickHeldFuture.tick_held_future_main
    (TcpLayerTopTimersTickRelOut.slotInv_bumped rel rows.1 notBefore dueBefore rfl present) rfl
    (guard.1.1.with_now _) guard.1.2 guard.2 notTimeWait bumped
  obtain ⟨kept, atNow, own, timed, ⟨cs', reads', rows', nb', due', off, logged, recStep⟩, gen, _, state⟩ :=
    TcpLayerTopTimersTickHeldFuture.held_future_main_rel
      rel reads rows.1 notBefore dueBefore rfl present mutable guard.1 guard.2 (rows.reads present last).iss_guard notTimeWait released
  obtain ⟨probes, cs'', rel', atNow', own', timed', reads'', rows'', nb'', due'', off', _⟩ :=
    probe_after_main_plus reads rows (fun _ => .of_slot inv four guard.1.1.idle_kept.1 guard.1.1.idle_kept.2.1)
      logged gen state mutable present rfl atNow own timed kept reads'
      ⟨rows', recStep rows.2⟩ nb' due' probe
      (fun probing _ => ready probing (rows.reads present last).fin_past_iss)
  have step : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row1 := by
    simpa [TcpLayerTickRowForTake.TickRun, guard.1.1.wake_due] using bumped
  have out := TcpLayerTopTimersTickRelOut.tick_row_out_of_due present mutable
    (Or.inl guard.1.1.wake_due) step (probe.state.imp (·.trans state) id) ⟨_, rel', atNow', own_of_timerMade own'⟩ tick
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s i s.clock r row1 back mutable step] at tick
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj tick)
  have current := TcpLayerTopTimersTickRelOut.slotSome_of_slotUpdate
    (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) mutable) present
  exact ⟨out, _, .of_stayed current (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four)
    (probe.state.imp (·.trans state) id), rel', atNow', own', cs'', reads'', rows'', nb'', due'', fun n other => (off' n
    (TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen ▸ other)).trans (off n other), timed'⟩

end TcpLayerTopRowsInvPlusPrepare
