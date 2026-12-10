import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Finished.PrepareNoneContinuations
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareMixedQuietResetRows
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Tw.TickRowTwRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerTopTimersWake (Hot planOf MinIn NearWork earliest_loop_spec near_max_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopTimersPlan (planOf_total ack_owed_plan_not_nothing pull_nothing_no_pending)
open TcpLayerTopTimersWakeStep (isDefRow HotNonDefIn NonDefLeIn earliest_deferred_spec
  earliest_deferred_loop_spec dwalkEnd)
open TcpLayerHostWalks (walk dwalk)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersQuiet (prepare_none_quiet)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersFinished

variable {cookieKey : Option TcpCookieKey}

section Main

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Compatibility wrapper for callers carrying the former explicit progress facts. -/
theorem prepare_none_finished
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hRel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (hpull : (tcpTakes mem).pull s' now = ok (.Nothing, s''))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_max : w.val = U64.max)
    (hrec : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest (l ++ es)))
    (hno_def : ∀ i row, SlotSome mem s' i row →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hfin_prog : ∀ cs' i row inc,
      ActiveRowInc mem laws s' cs' (l ++ es) i row inc →
      row.send.fin = conn.Fin.Queued →
      RowReadyOrDeferred row ∨ row.send.una.val < row.send.max.val ∨
        TcpLayerTopInv.QueuedOutputTimer row s'.clock) :
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Finished (l ++ es) := by
  exact (fun _ _ => prepare_none_finished_of_rel mem now w hRel hprep hRel' hpull hwake hw_max hrec)
    hno_def hfin_prog

/-- The full prepare step for a scan of quiet slots and pending resets,
including exhaustion without a packet. -/
theorem prepare_mixed_quiet_reset_step
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (rows : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      (TcpLayerTier1.offerWakeActive row = true → effNow s now < row.incarnation.timers.wake) ∧
      (row.owes = true → row.reset ≠ .None))
    [noCookie : NoCookieKey cookieKey] :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey
    ∃ o after es, m.LayerInst.prepare s now = ok (o, after) ∧
      Rel after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
            out'.length = hd.len.val ∧
            Rel after' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
          Rel after' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
          Rel after' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ next, m.pull after now = ok (.Nothing, next)) →
          (∀ w : U64, m.LayerInst.wake after = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake after = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro m r Rel
  obtain ⟨result, after, es, run, kept, atNow, onTime, selected⟩ :=
    TcpLayerTopTimersProgressWrap.prepare_mixed_quiet_reset_rows mem now rel empty clear rows
  refine ⟨result, after, es, run, kept, atNow, ?_, ?_⟩
  · intro hd someHeader
    obtain ⟨limit, emit, unsent, deferred⟩ := selected hd someHeader
    exact ⟨limit, trivial, onTime, emit, unsent, deferred⟩
  · intro noHeader
    subst result
    exact prepare_none_continuations mem now rel run kept onTime

#print axioms prepare_none_finished

end Main

section TimeWait

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

open TcpLayerTickRowForTake (TickRun raiseFlags stateClosed tick_row_for_take_spec)
open TcpLayerTopTimersProgress (offer_after_tick_of_row_tick offer_after_tick_clock_update
  offer_of_active_wake offer_tail_not_owed_records)

/-- The native due offer closes the selected TIME-WAIT row, queues its report,
and preserves every other slot for the remaining prepare scan. -/
theorem offer_time_wait_due_records {s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (present : SlotSome mem s i row)
    (wake : row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true)
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (expires : row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ (effNow s now).val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (effNow s now = seq.FAR ∧ row.incarnation.tw_at_far = true)))
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let t := r.clock l now
    ∃ after events, Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (none, after) ∧
      TcpTopRel mem laws config key cookieKey after (l ++ events) h ∧ r.At t events ∧ OnTime r l events t t ∧
      after.reports_owed = true ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem { s with clock := effNow s now } after i ∧
      ∃ closed, SlotSome mem after i closed ∧ closed.state = .Closed ∧
        closed.reports.close = .Normal ∧ closed.reports.pending = true ∧
        closed.owes = false ∧ closed.timers.wake = seq.FAR := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  let eff := effNow s now
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rows, before, due⟩ := rel.witness
  obtain ⟨count, counted, inside, read⟩ := present
  obtain ⟨observed, back, observedRead, mutable⟩ := laws.rows.1 s.rows i
  rw [read] at observedRead
  cases ok_inj observedRead
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  obtain ⟨sameCount, writeRead⟩ := laws.rows.2.1 s.rows i row back mutable row
  have sameRead (j : Usize) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row written.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
    rw [writeRead j]
    split
    · rename_i same
      simpa only [same] using read.symm
    · rfl
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := ⟨rfl, sameCount, sameRead⟩
  obtain ⟨writtenRel, writtenRows, writtenBefore, writtenDue⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records observed rel reads rows before due
  let clocked := TcpLayerStepClock.stepped written now
  obtain ⟨_, sameRows, clockEq, _, clockedRel, clockedReads, clockedRows, clockedBefore,
    clockedDue, atClock, onClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now writtenRel reads writtenRows writtenBefore writtenDue
  have clockedEq : clocked = { written with clock := eff } := by
    unfold clocked TcpLayerStepClock.stepped eff effNow
    change (if TcpLayerStepClock.clockAt now > s.clock then { written with clock := TcpLayerStepClock.clockAt now } else written) =
      { written with clock := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock }
    split <;> rfl
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = written.rows from sameRows, sameCount, sameRead i]
    exact ⟨count, counted, inside, read⟩
  obtain ⟨found, tickBack, tickRead, tickMutable⟩ := laws.rows.1 written.rows i
  rw [sameRead i, read] at tickRead
  cases ok_inj tickRead
  have tickWrite : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut clocked.rows i =
      ok (some row, tickBack) := by rwa [show clocked.rows = written.rows from sameRows]
  let bumped := if row.now.val < eff.val then eff else row.now
  let reports := { row.reports with close := conn.CloseReport.Normal, pending := true }
  let closed := TcpLayerTopCloseSpec.closedRow { row with now := bumped, reports := reports }
  have dueNative : TcpLayerTopCloseSpec.isTimeWaitDue row eff = true :=
    (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row eff).mpr
      ⟨expires.1, expires.2.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  have checked : conn.Conn.time_wait_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := bumped } eff = ok true := by
    rw [TcpLayerTopCloseSpec.time_wait_due_spec]
    exact congrArg ok dueNative
  have native : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff = ok closed :=
    TcpLayerTopCloseSpec.tick_time_wait_due_spec _ _ _ _ row eff checked
  have bumpedRun := (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row eff).trans native
  have wakeDue := TcpLayerTopTimersProgress.offerWakeDue_cases wake.1 wake.2
  have tickSpec : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff closed := by
    unfold TickRun
    rw [ite_eq_left wakeDue]
    exact bumpedRun
  let ticked : Tcp M Bf Rn Rw Ow := raiseFlags closed { clocked with rows := tickBack (some closed) }
  have tickedRun : Tcp.tick_row_for_take mem clocked i eff = ok (stateClosed closed.state, ticked) := by
    rw [tick_row_for_take_spec mem clocked i eff row closed tickBack tickWrite tickSpec]
  obtain ⟨tickEvents, tickRel, atTick, _, _, _, _, _, exactReads⟩ :=
    TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing clockedRel clockedReads clockedRows
      clockedBefore clockedDue (show clocked.clock = eff from clockEq) clockedSlot tickWrite bumpedRun expires
  obtain ⟨cs', tickReads, tickRows, tickBefore, tickDue, _, onTick⟩ := exactReads
  have tickRel' : TcpTopRel mem laws config key none ticked ((l ++ clockEvents) ++ tickEvents) h := tickRel
  obtain ⟨tickCount, tickReadRow⟩ := laws.rows.2.1 clocked.rows i row tickBack tickWrite closed
  have tickSlot : SlotSome mem ticked i closed := by
    refine ⟨count, ?_, inside, ?_⟩
    · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (tickBack (some closed)) = ok count
      rw [tickCount, show clocked.rows = written.rows from sameRows, sameCount, counted]
    · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (tickBack (some closed)) i = ok (some closed)
      rw [tickReadRow i]
      simp
  obtain ⟨actual, planBack, actualRead, planWrite⟩ := laws.rows.1 ticked.rows i
  have readClosed : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i = ok (some closed) := by
    obtain ⟨_, _, _, read⟩ := tickSlot
    exact read
  rw [readClosed] at actualRead
  cases ok_inj actualRead
  have quiet : closed.owes = false := by
    change (match row.reset with | .None => false | .Owed .. => true) = false
    rw [rows.live_no_reset i row ⟨count, counted, inside, read⟩ (by rw [expires.1]; intro contradiction; cases contradiction)]
  obtain ⟨tail, update, finalRel, _, _, _, _, _, _⟩ :=
    offer_tail_not_owed_records mem now tickRel' tickReads tickRows tickBefore tickDue tickSlot planWrite quiet
  have finalSlot := (TcpLayerTopTimersTickFrame.slot_cases update tickSlot i closed).2
    (Or.inl ⟨rfl, rfl⟩)
  have offer := (offer_of_active_wake mem now mutable wake.1 wake.2).trans
    ((offer_after_tick_of_row_tick mem tickMutable wakeDue ready native
      (by simpa only [clockedEq] using tickedRun) planWrite).trans tail)
  have cap : eff.val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  rw [cap] at atTick onTick
  refine ⟨_, clockEvents ++ tickEvents, offer, ?_, ?_, ?_, ?_, ?_,
    closed, finalSlot, rfl, rfl, rfl, quiet, by unfold closed TcpLayerTopCloseSpec.closedRow; rewrite [conn.Timers.NONE_eq]; rfl⟩
  · simpa only [List.append_assoc] using finalRel
  · intro ev member
    exact (List.mem_append.1 member).elim (atClock ev) (atTick ev)
  · intro recoverable
    simpa only [List.append_assoc] using onTick (onClock recoverable)
  · change closed.reports.pending || clocked.reports_owed = true
    rfl
  · refine ⟨update.clock.trans clockEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?count, ?other⟩
    case count =>
      exact update.count.trans (tickCount.trans
        (by rw [show clocked.rows = written.rows from sameRows]; exact sameCount))
    case other =>
      intro j other
      refine (update.other j other).trans ?_
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (tickBack (some closed)) j = _
      rw [tickReadRow j, ite_eq_right other, show clocked.rows = written.rows from sameRows]
      exact sameRead j
    all_goals simp [ticked, raiseFlags, clockedEq, written]

#print axioms offer_time_wait_due_records

end TimeWait

section PrepareTimeWait

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The native scan can finish without a header while closing due
TIME-WAIT rows among quiet slots and preserving every queued report. -/
theorem prepare_quiet_and_time_wait_due
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (readyRows : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      ((TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake) ∧ row.owes = false) ∨
      (row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧ row.state = .TimeWait ∧
        ((row.timers.time_wait.val ≤ (effNow s now).val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
          (effNow s now = seq.FAR ∧ row.incarnation.tw_at_far = true)))
    [noCookie : NoCookieKey cookieKey] :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ after es, m.LayerInst.prepare s now = ok (none, after) ∧
      TcpTopRel mem laws config key cookieKey after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro m r
  let t := r.clock l now
  let Allowed (row : conn.Conn Bf Rn) : Prop :=
    ((TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake) ∧ row.owes = false) ∨
    (row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true) ∧
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧ row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ (effNow s now).val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (effNow s now = seq.FAR ∧ row.incarnation.tw_at_far = true))
  let Ready (len : Option Usize) (current : Tcp M Bf Rn Rw Ow) : Prop :=
    len = none ∧ ∃ prior, TcpTopRel mem laws config key none current (l ++ prior) h ∧
      r.At t prior ∧ OnTime r l prior t t ∧ effNow current now = effNow s now ∧
      ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row current.rows i = ok (some row) →
        Allowed row
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have initial : Ready none s := by
    refine ⟨rfl, [], by simpa only [List.append_nil] using rel, ?_, ?_, rfl, readyRows⟩
    · intro _ impossible
      cases impossible
    · intro recoverable
      simpa only [List.append_nil] using recoverable
  have visit (current : Tcp M Bf Rn Rw Ow) (i : Usize)
      (invariant : Ready none current) (inside : i < count) :
      ∃ length next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧ Ready length next := by
    have keep := invariant
    obtain ⟨_, prior, currentRel, priorAt, priorTime, eff, allowed⟩ := invariant
    obtain ⟨cs, reads, currentRows, notBefore, due⟩ := currentRel.witness
    obtain ⟨currentCount, currentCounted, _⟩ := currentRows.count_ok
    obtain ⟨found, back, read, write⟩ := laws.rows.1 current.rows i
    cases found with
    | none =>
      refine ⟨none, current, ?_, keep⟩
      simp only [TcpEffect.Tcp.offer_eq]
      rw [write, bind_ok, uncurry_apply_pair, laws.rows.2.2.2 current.rows i back write]
    | some row =>
      have bound : i < currentCount := by
        change i.val < currentCount.val
        by_contra outside
        have absent := laws.rows.2.2.1 current.rows currentCount i currentCounted (by omega)
        rw [read] at absent
        cases ok_inj absent
      have present : SlotSome mem current i row := ⟨currentCount, currentCounted, bound, read⟩
      rcases allowed i row read with ⟨future, quiet⟩ | ⟨wake, notDeferred, expires⟩
      · obtain ⟨tail, update, kept, _, _, _, _, _, _⟩ :=
          TcpLayerTopTimersProgress.offer_tail_not_owed_records mem now currentRel reads currentRows
            notBefore due present write quiet
        have offer := (TcpLayerTopTimersProgress.offer_of_not_due mem now write
          (by rw [eff]; exact future)).trans tail
        refine ⟨none, _, offer, rfl, prior, kept, priorAt, priorTime, ?_, ?_⟩
        · exact eff
        · intro j another readAfter
          apply allowed j another
          by_cases same : j = i
          · subst j
            exact read.trans (update.at_row.symm.trans readAfter)
          · exact (update.other j same).symm.trans readAfter
      · have sameTime : r.clock (l ++ prior) now = t := by
          rw [← TcpLayerTopTimersReset.effNow_eq_clock now currentRel.clock_inv, eff]
          exact TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
        obtain ⟨next, events, offer, kept, timed, onTime, _, frame, closed, slot, closedState, _, _, quiet, far⟩ :=
          offer_time_wait_due_records now currentRel present
            (by rw [eff]; exact wake) notDeferred (by rw [eff]; exact expires)
        have nextEff : effNow next now = effNow s now := by
          apply UScalar.eq_of_val_eq
          have clock : next.clock = effNow current now := frame.clock
          rw [effNow_val, clock, eff, effNow_val]
          omega
        refine ⟨none, next, offer, rfl, prior ++ events, ?_, ?_, ?_, nextEff, ?_⟩
        · simpa only [List.append_assoc] using kept
        · intro event member
          rw [sameTime] at timed
          exact (List.mem_append.1 member).elim (priorAt event) (timed event)
        · intro recoverable
          rw [sameTime] at onTime
          simpa only [List.append_assoc] using onTime (priorTime recoverable)
        · intro j another readAfter
          by_cases same : j = i
          · subst j
            obtain ⟨_, _, _, closedRead⟩ := slot
            obtain rfl := Option.some.inj (ok_inj (closedRead.symm.trans readAfter))
            refine Or.inl ⟨fun active => ?_, quiet⟩
            have inactive : TcpLayerTier1.offerWakeActive closed = false := by
              have state : closed.incarnation.state = .Closed := closedState
              have wake : closed.incarnation.timers.wake = seq.FAR := far
              simp [TcpLayerTier1.offerWakeActive, state, wake]
            rw [inactive] at active
            cases active
          · exact allowed j another ((frame.other j same).symm.trans readAfter)
  obtain ⟨length, scanned, chosen, noHeader, es, kept, timed, onTime, _, _⟩ :=
    TcpLayerTopTimersProgressWrap.choose_len_of_row_offers_when_empty mem s now count counted
      empty clear Ready initial visit
  subst length
  let after : Tcp M Bf Rn Rw Ow := { scanned with prepared := .Nothing }
  have run : m.LayerInst.prepare s now = ok (none, after) := by
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    simp only [TcpEffect.Tcp.layer_prepare_eq]
    rw [chosen, bind_ok]
    rfl
  obtain ⟨cs, reads, finalRows, notBefore, due⟩ := kept.witness
  have finalKept : TcpTopRel mem laws config key none after (l ++ es) h :=
    { kept := kept.kept
      clock_inv := { kept.clock_inv with }
      host_queue := { kept.host_queue with }
      witness := ⟨cs, reads, { finalRows with }, { notBefore with }, { due with }⟩
      no_wire_close := kept.no_wire_close
      no_rtt_cleared := kept.no_rtt_cleared
      open_first := kept.open_first }
  exact ⟨after, es, run, finalKept, timed, onTime⟩

#print axioms prepare_quiet_and_time_wait_due

end PrepareTimeWait
end TcpLayerTopTimersFinished
