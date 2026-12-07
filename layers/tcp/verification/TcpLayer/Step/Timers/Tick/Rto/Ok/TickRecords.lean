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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.ArrivalDueTickRecords
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.OfferDueRecords
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.Tick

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
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet

section

open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The real loop handles empty, quiet and due rows in order, using the
retained histories for the later rows' retransmission evidence. -/
theorem tick_loop_records {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i count : Usize}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (ranges : ∀ j row, i.val ≤ j.val → SlotSome mem s j row →
      TickRecordInputs laws config key cs j row s.clock)
    (deferred : TickDeferredReceipt laws config key) :
    TickLoopResult laws config key s l h count i := by
  generalize remaining : count.val - i.val = n
  induction n using Nat.strong_induction_on generalizing s cs l i with
  | h n ih =>
    by_cases inside : i < count
    · have room : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨next, advance, nextValue⟩ := TcpLayerScoreboard.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) room)
      have nextEq : next.val = i.val + 1 := by simpa using nextValue
      have less : count.val - next.val < n := by
        have : i.val < count.val := inside
        omega
      have continueWith (middle : Tcp M Bf Rn Rw Ow) (events : List (CallsEv Msg))
          (histories : Nat → List (Inc Msg))
          (step : TcpLayerTopTimersTickHost.tickLoopOn mem s s.clock count i = TcpLayerTopTimersTickHost.tickLoopOn mem middle s.clock count next)
          (clock : middle.clock = s.clock)
          (countMiddle : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count middle.rows = ok count)
          (kept : TcpTopRel mem laws config key middle (l ++ events) h)
          (atNow : (tcpHostForm config.receive_bytes key).At s.clock.val events)
          (own : ∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e)
          (timed : Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l events
            s.clock.val s.clock.val)
          (readsMiddle : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ events)) histories)
          (rowsMiddle : RowsInv mem laws config key middle histories (l ++ events))
          (notBeforeMiddle : NotBeforeInv mem laws middle histories (l ++ events))
          (dueMiddle : DueInv mem laws middle histories (l ++ events))
          (later : ∀ j row, next.val ≤ j.val → SlotSome mem middle j row →
            TickRecordInputs laws config key histories j row middle.clock) :
          TickLoopResult laws config key s l h count i := by
        obtain ⟨after, more, cs', run, finalClock, finalCount, finalRel, finalAt, finalOwn,
          finalTimed, finalReads, finalRows, finalNotBefore, finalDue⟩ :=
            ih _ less (s := middle) (cs := histories) (l := l ++ events) (i := next)
              kept readsMiddle rowsMiddle notBeforeMiddle dueMiddle countMiddle later rfl
        rw [clock] at run finalAt finalTimed
        refine ⟨after, events ++ more, cs', step.trans run, finalClock.trans clock, finalCount,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [List.append_assoc] using finalRel
        · intro e member
          exact (List.mem_append.1 member).elim (atNow e) (finalAt e)
        · intro e member
          exact (List.mem_append.1 member).elim (own e) (finalOwn e)
        · intro recoverable
          simpa only [List.append_assoc] using finalTimed (timed recoverable)
        · simpa only [List.append_assoc] using finalReads
        · simpa only [List.append_assoc] using finalRows
        · simpa only [List.append_assoc] using finalNotBefore
        · simpa only [List.append_assoc] using finalDue
      obtain ⟨o, back, read, readMut⟩ := laws.rows.1 s.rows i
      have nilAt : (tcpHostForm config.receive_bytes key).At s.clock.val [] := by
        intro _ found
        cases found
      have nilOwn : ∀ e ∈ ([] : List (CallsEv Msg)), (tcpHostForm config.receive_bytes key).Own e := by
        intro _ found
        cases found
      cases o with
      | none =>
        apply continueWith s [] cs (TcpLayerTopTimersTickHost.tick_loop_step_empty laws s s.clock
          count i next back inside readMut advance) rfl counted
          (by simpa only [List.append_nil] using rel) nilAt nilOwn (onTime_no_events l _)
          (by simpa only [List.append_nil] using reads)
          (by simpa only [List.append_nil] using rows)
          (by simpa only [List.append_nil] using notBefore)
          (by simpa only [List.append_nil] using dueBefore)
        intro j row lo
        exact ranges j row (by omega)
      | some row =>
        have present : SlotSome mem s i row := ⟨count, counted, inside, read⟩
        by_cases due : TcpLayerTopTimersTickEarly.TickDue row s.clock
        · have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
          obtain ⟨next', _, _, closed, middle, advance', _, _, tick, iteration⟩ :=
            tick_loop_due_run inv present counted due
          have sameNext : next' = next := TcpLayerScoreboard.ok_inj (advance'.symm.trans advance)
          subst next'
          obtain ⟨out, events, kept, atNow, own, cs', reads', rows', notBefore', due', records, timed⟩ :=
            tick_row_due_records rel reads rows notBefore dueBefore present tick due
              (ranges i row (Nat.le_refl _) present) deferred
          obtain ⟨_, _, _, _, frame, _⟩ := out
          apply continueWith middle events cs' iteration frame.clock (frame.count.trans counted)
            kept atNow own timed reads' rows' notBefore' due'
          intro j later lo found
          have distinct : j ≠ i := fun eq => by subst j; omega
          have idNe : slotRecordId j later ≠ slotRecordId i row :=
            fun same => distinct (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
          rw [frame.clock]
          exact (ranges j later (by omega) ((frame.slotSome_iff_of_ne distinct).mp found)).of_same
            (records _ idNe)
        · obtain ⟨iteration, frame, kept, rows', notBefore', due'⟩ :=
            TcpLayerTopTimersTickHost.tick_loop_step_quiet rel reads rows notBefore dueBefore
              present inside advance due readMut
          apply continueWith { s with rows := back (some row) } [] cs iteration frame.clock
            (frame.count.trans counted) (by simpa only [List.append_nil] using kept) nilAt nilOwn
            (onTime_no_events l _) (by simpa only [List.append_nil] using reads)
            (by simpa only [List.append_nil] using rows')
            (by simpa only [List.append_nil] using notBefore')
            (by simpa only [List.append_nil] using due')
          intro j later lo found
          have distinct : j ≠ i := fun eq => by subst j; omega
          have old : SlotSome mem s j later := by
            unfold SlotSome at found
            rwa [frame.count, frame.other j distinct] at found
          rw [frame.clock]
          exact ranges j later (by omega) old
    · refine ⟨s, [], cs, TcpLayerTopTimersTickHost.tick_loop_done mem s s.clock count i inside,
        rfl, counted, ?_, ?_, ?_, onTime_no_events l _, ?_, ?_, ?_, ?_⟩
      · simpa only [List.append_nil] using rel
      · intro _ found
        cases found
      · intro _ found
        cases found
      · simpa only [List.append_nil] using reads
      · simpa only [List.append_nil] using rows
      · simpa only [List.append_nil] using notBefore
      · simpa only [List.append_nil] using dueBefore

/-- The public tick invokes the verified loop at the clock returned by
its actual clock step, starting at the first slot. -/
theorem tick_records_at_clocked {s clocked : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now effective : U64} {count : Usize}
    (step : Tcp.step_clock mem s now = ok (effective, clocked))
    (clock : clocked.clock = effective)
    (rel : TcpTopRel mem laws config key clocked l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key clocked cs l)
    (notBefore : NotBeforeInv mem laws clocked cs l) (due : DueInv mem laws clocked cs l)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok count)
    (ranges : ∀ j row, SlotSome mem clocked j row →
      TickRecordInputs laws config key cs j row clocked.clock)
    (deferred : TickDeferredReceipt laws config key) :
    Tcp.tick mem s now = TcpLayerTopTimersTickHost.tickLoopOn mem clocked clocked.clock count 0#usize ∧
      TickLoopResult laws config key clocked l h count 0#usize := by
  constructor
  · rw [TcpEffect.Tcp.tick_eq, step, bind_ok]
    simp only [uncurry_apply_pair, counted, bind_ok, clock, TcpLayerTopTimersTickHost.tickLoopOn]
  · exact tick_loop_records rel reads rows notBefore due counted
      (fun j row _ present => ranges j row present) deferred

/-- The public tick composes the actual clock step and row loop. The
combined event suffix preserves recoverability at the effective clock. -/
theorem tick_records {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (ranges : ∀ i row, SlotSome mem s i row →
      TickRecordInputs laws config key cs i row (TcpLayerStepClock.effNow s now))
    (deferred : TickDeferredReceipt laws config key) :
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ after events cs',
      Tcp.tick mem s now = ok after ∧ after.clock.val = t ∧
      TcpTopRel mem laws config key after (l ++ clockEvents ++ events) h ∧
      (tcpHostForm config.receive_bytes key).At t (clockEvents ++ events) ∧
      (∀ e ∈ clockEvents ++ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ events) t t ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ clockEvents ++ events)) cs' ∧
      RowsInv mem laws config key after cs' (l ++ clockEvents ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ clockEvents ++ events) ∧
      DueInv mem laws after cs' (l ++ clockEvents ++ events) := by
  dsimp only
  obtain ⟨step, sameRows, clock, effective, kept, nextReads, nextRows,
    nextNotBefore, nextDue, clockAt, clockTimed⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows notBefore due
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have countClocked : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      (TcpLayerStepClock.stepped s now).rows = ok count := by
    rw [sameRows]
    exact counted
  obtain ⟨eq, after, events, cs', run, afterClock, _, related, eventsAt, own, eventsTimed, finalReads,
    finalRows, finalNotBefore, finalDue⟩ :=
      tick_records_at_clocked step clock kept nextReads nextRows nextNotBefore nextDue countClocked
        (by
          intro i row slot
          rw [clock]
          unfold SlotSome at slot
          rw [sameRows] at slot
          exact ranges i row slot) deferred
  have clockValue := congrArg (fun c : U64 => c.val) clock
  rw [clockValue, effective] at eventsAt eventsTimed
  refine ⟨after, events, cs', eq.trans run, ?_, related, ?_, ?_, ?_,
    finalReads, finalRows, finalNotBefore, finalDue⟩
  · rw [afterClock, clockValue, effective]
  · intro e found
    exact (List.mem_append.1 found).elim (clockAt e) (eventsAt e)
  · intro e found
    rcases List.mem_append.1 found with clockEvent | event
    · split at clockEvent
      · obtain rfl := List.mem_singleton.1 clockEvent
        exact ⟨rfl, rfl⟩
      · cases clockEvent
    · exact own e event
  · intro recoverable
    simpa only [List.append_assoc] using eventsTimed (clockTimed recoverable)

#print axioms tick_records
#print axioms tick_records_at_clocked
#print axioms tick_loop_records
end
end TcpLayerTopTimersTickRtoOk
