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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Out.TickRowOutReturnTwWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.TickRowOutBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoOk

open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseIdle (TickCloseAt tick_row_out_close_with_timing)
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet

section

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A selected native timer branch updates its slot and the timed host records. -/
def SelectedTickReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (guard : conn.Conn Bf Rn → U64 → Prop)
    (events : Option (List (CallsEv Msg) → Prop) := none) : Prop :=
  ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i r → guard r s.clock →
    Tcp.tick_row_for_take mem s i s.clock = ok (closed, s') →
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
      match events with
      | none => TickRowRecords laws config key s' cs l h (slotRecordId i r) s.clock
      | some allowed => ∃ es, allowed es ∧ TickRowRecordsAfter laws config key s' cs l h
          (slotRecordId i r) s.clock es

/-- Waiting handoffs run the ordinary retry or release ECN pacing. When
pacing releases, the restored deadline determines whether the retry runs now. -/
structure TickDeferredReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  unheld : SelectedTickReceipt laws config key TickDeferredDue
  heldFuture : SelectedTickReceipt laws config key
    (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
    (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es)
  heldExpiry : SelectedTickReceipt laws config key
    (fun row now => TickHeldDeferred row now ∧ DeferredDeadlineDue row now)

/-- The actual tick alternatives in source order (`cs`-scoped `TickRecordInputsCs`). -/
theorem tick_row_due_records_cs {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock)
    (inputs : TickRecordInputsCs laws config key cs i r s.clock)
    (arming : OrphanDeadlineRead (cs (slotRecordId i r)) r)
    (deferred : TickDeferredReceipt laws config key) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecords laws config key s' cs l h (slotRecordId i r) s.clock := by
  have calmOut (calm : TcpLayerTopTimersTickCalm.TickCalm
      { r with now := if s.clock > r.now then s.clock else r.now } s.clock) :
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
      TickRowRecords laws config key s' cs l h (slotRecordId i r) s.clock := by
    obtain ⟨out, kept, newRows, newNotBefore, newDue⟩ :=
      TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records rel reads rows notBefore dueBefore
        rfl present due calm tick
    refine ⟨out, [], ?_, ?_, ?_, cs, ?_, ?_, ?_, ?_, (fun _ _ => rfl), onTime_no_events l _⟩
    · simpa only [List.append_nil] using kept
    · intro _ found
      cases found
    · intro _ found
      cases found
    · simpa only [List.append_nil] using reads
    · simpa only [List.append_nil] using newRows
    · simpa only [List.append_nil] using newNotBefore
    · simpa only [List.append_nil] using newDue
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv due
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead
    rw [readMut, TcpLayerScoreboard.ok_inj slotRead]
  obtain ⟨row, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  have closeOut (closes : TickCloseAt cs i r s.clock) :=
    (tick_row_out_close_with_timing reads rows notBefore dueBefore rel rfl present closes tick).2
  by_cases tw : TcpLayerTopTimersTickReturnRun.TwDue r s.clock
  · exact closeOut (Or.inl tw)
  by_cases orphan : TcpEffect.isFinWait2Due r s.clock = true
  · obtain ⟨released, state, _⟩ := TcpEffect.isFinWait2Due_iff.mp orphan
    exact closeOut (Or.inr (Or.inl ⟨orphan, fun inc last => arming inc last released state⟩))
  · have wake := TcpLayerTopTimersTickRelCalm.finite_wake_before_close inv due tw orphan
    by_cases idle : TcpLayerTopTimersTickRow.IdleCloseDue r s.clock
    · exact closeOut (Or.inr (Or.inr ⟨wake, tw, orphan, idle⟩))
    · have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose r s.clock :=
        TcpLayerTopTimersTickCalmIdle.IdleNoClose.of_not_due idle
      by_cases retransmit : r.timers.retransmit.val ≤ s.clock.val ∧
          r.timers.retransmit.val < seq.FAR.val
      · by_cases outstanding : r.send.una.val < r.send.max.val
        · by_cases hit : RtoR2Hit r s.clock
          · by_cases synReceived : r.state = .SynReceived
            · have returnDue : TcpLayerTopTimersTickReturnRun.ReturnDue r s.clock :=
                { syn_received := synReceived, wake_due := wake, idle_kept := noIdle,
                  retransmit_due := retransmit, outstanding := outstanding, r2_hit := hit }
              by_cases saved : r.reopen.from_tw = true ∧ r.reopen.saved.isSome = true
              · obtain ⟨out, es, kept, atNow, own, _, records⟩ :=
                  TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_with_timing
                    rel reads rows notBefore dueBefore rfl present ⟨returnDue, saved⟩
                    (inputs.2.1 four outstanding hit).1 tick
                exact ⟨out, es, kept, atNow, own, records⟩
              · by_cases passive : TcpLayerReturnsToListen.returnsToListen r = true
                · obtain ⟨out, es, kept, atNow, own, _, records⟩ :=
                    TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing
                      rel reads rows notBefore dueBefore rfl present ⟨returnDue, saved, passive⟩
                      (inputs.2.1 four outstanding hit).1 tick
                  exact ⟨out, es, kept, atNow, own, records⟩
                · exact TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                    reads rows notBefore dueBefore rel rfl present wake ⟨noIdle.1, noIdle.2.1⟩ retransmit outstanding hit
                    (inputs.2.1 four outstanding hit).2
                    (by rintro ⟨_, savedOrPassive⟩; exact savedOrPassive.elim saved passive) tick
            · exact TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                reads rows notBefore dueBefore rel rfl present wake ⟨noIdle.1, noIdle.2.1⟩ retransmit outstanding hit
                (inputs.2.1 four outstanding hit).2
                (by rintro ⟨same, _⟩; exact synReceived same) tick
          · have branch : TickRtoBackoff r s.clock :=
              { time_wait_not_due := tw, wake_due := wake, idle_kept := noIdle,
                retransmit_due := retransmit, outstanding := outstanding, r2_not_hit := hit, orphan_not_due := orphan }
            have wf := inv.slot_wf.connected
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              inc, latest, _, _⟩ := wf four
            obtain ⟨init, last⟩ := List.getLast?_eq_some_iff.mp latest
            obtain ⟨out, _, _, _, _, kept, atNow, own, _, timed, cs', postReads,
              postRows, postNotBefore, postDue, otherRecords⟩ :=
                tick_row_out_backoff rel reads rows notBefore dueBefore present mutable last
                  branch run tick (inputs.1 branch init inc last).1 (inputs.1 branch init inc last).2
            exact ⟨out, _, kept, atNow, own, cs', postReads, postRows,
              postNotBefore, postDue, otherRecords, timed⟩
        · by_cases held : r.ecn.timer_hold = true
          · have release : TcpLayerTopTimersTickEcnShape.TickEcnRelease r s.clock :=
                { time_wait_not_due := tw, wake_due := wake, user_timeout_not_due := noIdle.1,
                  keep_alive_abort_not_due := noIdle.2.2,
                  retransmit_due := retransmit, no_outstanding := outstanding, timer_held := held,
                  orphan_not_due := orphan }
            cases marker : r.retrans.first_handoff with
            | None =>
              have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                r s.clock).trans run
              obtain ⟨out, es, kept, atNow, own, timed, _, cs', postReads,
                postRows, postNotBefore, postDue, otherRecords⟩ :=
                  TcpLayerTopTimersTickEcnRel.tick_row_out_ecn_release_with_records
                    rel reads rows notBefore dueBefore rfl present mutable release marker
                    (inputs.2.2.1 release marker) (inputs.2.2.2 release marker).1
                    (inputs.2.2.2 release marker).2 bumped tick
              exact ⟨out, es, kept, atNow, own, cs', postReads, postRows,
                postNotBefore, postDue, otherRecords, timed⟩
            | Deferred =>
              by_cases due : DeferredDeadlineDue r s.clock
              · exact deferred.heldExpiry s s' cs l h i r closed rel reads rows notBefore dueBefore present
                  ⟨⟨release, marker⟩, due⟩ tick
              · obtain ⟨out, es, _, records⟩ := deferred.heldFuture s s' cs l h i r closed rel reads rows
                  notBefore dueBefore present ⟨⟨release, marker⟩, due⟩ tick
                exact ⟨out, es, records⟩
          · have noHold : r.ecn.timer_hold = false := Bool.eq_false_iff.mpr held
            exact deferred.unheld s s' cs l h i r closed rel reads rows notBefore dueBefore present
              { time_wait_not_due := tw, wake_due := wake, idle_kept := noIdle,
                retransmit_due := retransmit, no_outstanding := outstanding, timer_unheld := noHold, orphan_not_due := orphan } tick
      · apply calmOut
        exact TcpLayerTopTimersTickCalm.TickCalm.withNow (row := r)
          ⟨tw, (fun _ => ⟨noIdle.1, noIdle.2.1, noIdle.2.2, retransmit⟩), orphan⟩ _

/-- The actual tick alternatives in source order. They read the selected
record as `TickRecordInputs` says. A saved TIME-WAIT return reads its path
history from the saved row invariant. -/
theorem tick_row_due_records {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock)
    (inputs : TickRecordInputs laws config key cs i r s.clock)
    (arming : OrphanDeadlineRead (cs (slotRecordId i r)) r)
    (deferred : TickDeferredReceipt laws config key) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecords laws config key s' cs l h (slotRecordId i r) s.clock :=
  tick_row_due_records_cs rel reads rows notBefore dueBefore present tick due
    (inputs.toCs l rows present) arming deferred

/-- An arrival first steps the host clock, then runs the selected due row's
native tick. Its returned state and log can be used for arrival redispatch:
the selected slot's state distinguishes a retained connection, a restored
listener or TIME-WAIT row, and a closed row. -/
theorem arrival_due_tick_records {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (due : TcpLayerTopTimersTickEarly.TickDue row (TcpLayerStepClock.effNow s now))
    (inputs : TickRecordInputs laws config key cs i row (TcpLayerStepClock.effNow s now))
    (arming : OrphanDeadlineRead (cs (slotRecordId i row)) row)
    (deferred : TickDeferredReceipt laws config key) :
    let eff := TcpLayerStepClock.effNow s now
    let clocked := TcpLayerStepClock.stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed ∨
        (row.state = .SynReceived ∧ (current.state = .Listen ∨ current.state = .TimeWait))) ∧
      TcpTopRel mem laws config key after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' ∧
      RowsInv mem laws config key after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ events) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l
        (clockEvents ++ events) eff.val eff.val := by
  dsimp only
  let clocked := TcpLayerStepClock.stepped s now
  obtain ⟨step, rowsSame, clockSame, time, clockedRel, clockedReads, clockedRows,
    clockedNotBefore, clockedDue, atClock, timelyClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore dueBefore
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = s.rows from rowsSame]
    exact present
  have dueAtClock : TcpLayerTopTimersTickEarly.TickDue row clocked.clock := by
    rw [show clocked.clock = _ from clockSame]
    exact due
  have inv := slotInv_of_invs clockedRel.clock_inv clockedRel.host_queue
    clockedRows clockedNotBefore clockedDue clockedSlot
  obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists clocked clocked.clock inv
      clockedSlot dueAtClock
  obtain ⟨out, events, kept, atTick, own, cs', keptReads, keptRows, keptNotBefore, keptDue,
    other, timelyTick⟩ := tick_row_due_records clockedRel clockedReads clockedRows
      clockedNotBefore clockedDue clockedSlot tick dueAtClock
      (by rw [show clocked.clock = _ from clockSame]; exact inputs) arming deferred
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, isClosed, state⟩ := out
  rw [show clocked.clock = _ from clockSame] at tick atTick timelyTick
  rw [← time] at atClock timelyClock
  refine ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, state,
    ?_, ?_, ?_, ?_, ?_, other, own, ?_, ?_⟩
  · simpa only [List.append_assoc] using kept
  · simpa only [List.append_assoc] using keptReads
  · simpa only [List.append_assoc] using keptRows
  · simpa only [List.append_assoc] using keptNotBefore
  · simpa only [List.append_assoc] using keptDue
  · intro e member t timeOf
    rcases List.mem_append.mp member with before | after
    · exact atClock e before t timeOf
    · exact atTick e after t timeOf
  · intro recoverable
    simpa only [List.append_assoc] using timelyTick (timelyClock recoverable)

#print axioms arrival_due_tick_records

/-- Classify the actual per-row tick, including the early no-timer path. -/
theorem tick_row_out_dispatch {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (inputs : TickRecordInputs laws config key cs i r s.clock)
    (arming : OrphanDeadlineRead (cs (slotRecordId i r)) r)
    (deferred : TickDeferredReceipt laws config key) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' := by
  by_cases due : TcpLayerTopTimersTickEarly.TickDue r s.clock
  · exact (tick_row_due_records rel reads rows notBefore dueBefore present tick due inputs arming
    deferred).1
  · exact TcpLayerTopTimersTickRelOut.tick_row_out_not_due rel rfl present due tick

#print axioms tick_row_out_dispatch

end
end TcpLayerTopTimersTickRtoOk
