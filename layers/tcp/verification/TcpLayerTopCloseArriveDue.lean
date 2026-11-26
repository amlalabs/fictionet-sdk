import TcpLayerTopTimersTickCloseIdle
import TcpLayerTopTimersTickRelCalm
import TcpLayerTopTimersReset
import TcpLayerTopCloseSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersTickEarly
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickRelCalm
open TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut

set_option autoImplicit false

namespace TcpLayerTopCloseArriveDue

/-- A receive reaching a selected TIME-WAIT deadline closes the actual slot and
keeps the clock and tick events for the next lookup. -/
theorem time_wait_arrival_tick {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true) :
    let clock := effNow s now
    let steppedHost := stepped s now
    ∃ after current events,
      Tcp.step_clock mem s now = ok (clock, steppedHost) ∧
      Tcp.tick_row_for_take mem steppedHost i clock = ok (true, after) ∧
      TickFrame mem steppedHost after i ∧
      SlotSome mem after i current ∧ current.state = .Closed ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      (tcpHostForm config.receive_bytes key).At clock.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val := by
  dsimp only
  let clock := effNow s now
  let steppedHost := stepped s now
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨state, deadline⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row clock).mp deadline
  have reached : row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ clock.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (clock = seq.FAR ∧ row.reopen.tw_at_far = true)) :=
    ⟨state, deadline.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  have due : TickDue row clock := Or.inr reached
  obtain ⟨cs, reads, rows, notBefore, dueBefore⟩ := rel.witness
  obtain ⟨clockRun, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore dueBefore
  have steppedSlot : SlotSome mem steppedHost i row := by
    unfold SlotSome
    rw [show steppedHost.rows = s.rows from sameRows]
    exact slot
  have inv := slotInv_of_invs steppedRel.clock_inv steppedRel.host_queue
    steppedRows steppedNotBefore steppedDue steppedSlot
  obtain ⟨finished, _, closed, after, tickNative, _, tickRun, flags⟩ :=
    tick_row_for_take_due_exists steppedHost clock inv steppedSlot due
  have dueNative := TcpLayerTopCloseSpec.time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := if row.now.val < clock.val then clock else row.now } clock
  have dueEq : TcpLayerTopCloseSpec.isTimeWaitDue
      { row with now := if row.now.val < clock.val then clock else row.now } clock =
      TcpLayerTopCloseSpec.isTimeWaitDue row clock := rfl
  rw [dueEq, (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row clock).mpr ⟨state, deadline⟩] at dueNative
  have exactClose := TcpLayerTopCloseSpec.tick_time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row clock dueNative
  rw [tickNative] at exactClose
  have finishedClosed : finished.state = .Closed :=
    congrArg conn.Conn.state (Result.ok_injective exactClose)
  have closedEq : closed = true := by
    have noListen : backToListen row.state finished.state = false := by
      rw [state, finishedClosed]
      rfl
    rw [(flags noListen).1, finishedClosed]
    rfl
  subst closed
  obtain ⟨out, tickEvents, kept, atTick, _, _, _, _, _, _, _, onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
      steppedReads steppedRows steppedNotBefore steppedDue steppedRel sameClock
      steppedSlot (Or.inl reached) tickRun
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, currentClosed, _⟩ := out
  rw [← clockTime] at atClock onTimeClock
  refine ⟨after, current, clockEvents ++ tickEvents, clockRun, tickRun, frame,
    currentSlot, currentClosed.mp rfl, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using kept
  · intro e member t timeOf
    rcases List.mem_append.mp member with before | after
    · exact atClock e before t timeOf
    · exact atTick e after t timeOf
  · intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)

#print axioms time_wait_arrival_tick

end TcpLayerTopCloseArriveDue
