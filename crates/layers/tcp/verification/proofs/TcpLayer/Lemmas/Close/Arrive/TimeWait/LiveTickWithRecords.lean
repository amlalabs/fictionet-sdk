import TcpLayer.Lemmas.Close.Arrive.TimeWait.NotWaits
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.LiveTick
import TcpLayer.Lemmas.Timers.Tick.Calm.Main
import TcpLayer.Lemmas.Timers.Tick.Calm.Rel
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveTimeWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Before an arrival is dispatched, a live TIME-WAIT tick preserves the
selected incarnation and frames all other slot records. -/
theorem live_timeWait_tick_with_records
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row ticked : conn.Conn Bf Rn} {rows : Rw}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (xs : List LayerEv)
    (below : tookBelow tcpReading h xs = []) (above : tookAbove tcpReading h xs = [])
    (up : ups xs = []) (down : downs xs = [])
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (selected : SlotSome mem s i row) (state : row.state = .TimeWait)
    (same : SameRows mem rows s.rows)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows i = ok (some row, back))
    (notDue : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (tick : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ticked)
    (keeps : TwPreserved row ticked (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock))
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l) (hDue : DueInv deviceMtu mem laws s cs l)
    (unaMax : row.send.una = row.send.max) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := form.clock l now
    let events := [CallsEv.clockTick t]
    let final : Tcp M Bf Rn Rw Ow :=
      { s with clock := TcpLayerStepClock.effNow s now, rows := back (some ticked) }
    TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ events) (h ++ xs) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu final cs (l ++ events) ∧
    NotBeforeInv deviceMtu mem laws final cs (l ++ events) ∧ DueInv deviceMtu mem laws final cs (l ++ events) ∧
    (RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws final cs) ∧
    form.At t events ∧ OnTime form l events t t := by
  dsimp only
  let eff := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  let started : Tcp M Bf Rn Rw Ow := { s with clock := eff, rows := rows }
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
  have effVal : eff.val = max s.clock.val (callTime now) :=
    (TcpLayerStepClock.effNow_val s now).trans (Nat.max_comm _ _)
  obtain ⟨clockRel, atTime, onTime, reads1, rows1, nb1, due1⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now xs below above up down
      rel hR hRows hNb hDue
  rw [TcpLayerStepClock.stepped_eq] at clockRel rows1 nb1 due1
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem started { s with clock := eff } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨startRel, startRows, startNb, startDue⟩ :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv_with eqStart clockRel rows1 nb1 due1
  have rowLe : row.now.val ≤ eff.val := by
    have before := rel.clock_inv.row_now_le i row selected
    rw [effVal]
    exact Nat.le_trans before (Nat.le_max_left _ _)
  obtain ⟨count, counted, index, read⟩ := selected
  have startSlot : SlotSome mem started i row :=
    ⟨count, same.1.trans counted, index, (same.2 i).trans read⟩
  have four : HasFourTuple row.state := by rw [state]; trivial
  have timeWaitNotDue : ¬ ((row.timers.time_wait.val ≤ eff.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
      (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
    have n := notDue
    unfold isTimeWaitDue at n
    rw [state] at n
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at n
    rintro (before | atFar)
    · exact n.1.elim (fun notFinite => notFinite before.2) (fun notReached => notReached before.1)
    · exact n.2.elim (fun notFar => notFar atFar.1) (fun flag => by
        change row.incarnation.tw_at_far = false at flag
        rw [flag] at atFar
        cases atFar.2)
  have startSlotInv := TcpLayerTopTimersTickSlot.slotInv_of_invs
    startRel.clock_inv startRel.host_queue startRows startNb startDue startSlot
  have notKaAbort : ¬ TcpLayerTopTimersTickRow.KeepAliveAbortDue row eff := by
    obtain ⟨idleMin, _, idleOffFar, idleOnDeadlines, _⟩ := startSlotInv.idle_deadlines_exact
    have inactive (idleOff : row.idle = .Off) :
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR := by
      obtain ⟨keepAlive, userTimeout, _⟩ := idleOffFar idleOff
      exact ⟨keepAlive, userTimeout⟩
    exact TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_not_eligible
      (fun h => by rcases h with h | h | h <;> exact conn.State.noConfusion (state.symm.trans h))
      ⟨idleMin, inactive, idleOnDeadlines⟩
  obtain ⟨inc, last, matched, _⟩ := ((startRows.slot_wf i row startSlot).connected four).matched
  have notClosed : row.state ≠ .Closed := by rw [state]; exact conn.State.noConfusion
  have calm : TcpLayerTopTimersTickCalm.TickCalm
      { row with now := if eff > row.now then eff else row.now } eff := by
    refine ⟨⟨fun due => timeWaitNotDue due.2, fun _ => ⟨?_, ?_, notKaAbort, ?_⟩,
        TcpEffect.not_fin_wait_2_due_of_state
          (by change row.state ≠ .FinWait2; rw [state]; exact conn.State.noConfusion)⟩,
      fun _ _ probes => timeWait_not_waits reads1 startRows startNb ⟨startSlot, notClosed, last, matched⟩ state
        probes.2.2.2⟩
    · exact fun due => notIdle ⟨due.2, due.1⟩
    · intro due
      exact due.2.2.2.1 state
    · intro due
      have finite : row.incarnation.timers.retransmit.val < seq.FAR.val := due.2
      rw [farRto] at finite
      exact (Nat.lt_irrefl _ finite).elim
  have stepped :
      let X := TcpLayerTickRowForTake.raiseFlags ticked { started with rows := back (some ticked) }
      TcpTopRel mem laws config key cookieKey deviceMtu X (l ++ [event]) (h ++ xs) ∧
        RowsInv mem laws config key cookieKey deviceMtu X cs (l ++ [event]) ∧
        NotBeforeInv deviceMtu mem laws X cs (l ++ [event]) ∧ DueInv deviceMtu mem laws X cs (l ++ [event]) := by
    intro X
    change (if (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) then
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if eff > row.now then eff else row.now } eff = ok ticked
      else ticked = { row with now := if eff > row.now then eff else row.now }) at tick
    by_cases fires : (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)
    · simp only [fires, ↓reduceIte] at tick
      exact TcpLayerTopTimersTickCalmRel.plain_main_rel startRel reads1 startRows startNb startDue rfl startSlot
        mutate four (TcpLayerTopTimersTickCalm.tick_calm_main startSlotInv four rfl (calm.withNow row.now)
          ((TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row eff).symm.trans tick))
    · simp only [fires, ↓reduceIte] at tick
      subst tick
      exact TcpLayerTopTimersTickHost.tick_row_quiet_rel_with_records startRel reads1 startRows startNb
        startDue rfl startSlot mutate
  have reports : (ticked.reports.pending || s.reports_owed) = s.reports_owed := by
    rw [keeps.reports]
    cases flag : s.reports_owed
    · have absent := rel.host_queue.reports_owed_sound flag i row ⟨count, counted, index, read⟩
      simp [absent]
    · simp
  have advice : (ticked.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    rw [keeps.retrans]
    cases flag : s.advice_owed
    · have absent := rel.host_queue.advice_owed_sound flag i row ⟨count, counted, index, read⟩
      simp [absent]
    · simp
  have final : (TcpLayerTickRowForTake.raiseFlags (M := M) ticked
      { started with rows := back (some ticked) } : Tcp M Bf Rn Rw Ow) =
      { s with clock := eff, rows := back (some ticked) } := by
    simp only [TcpLayerTickRowForTake.raiseFlags, started, reports, advice]
  obtain ⟨steppedRel, steppedRows, steppedNb, steppedDue⟩ := stepped
  rw [final] at steppedRel steppedRows steppedNb steppedDue
  have write := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (s := started)
    (row1 := ticked) mutate
  refine ⟨steppedRel, reads1, steppedRows, steppedNb, steppedDue, ?_, atTime, onTime⟩
  intro records
  exact TcpLayerTopRowsInvPlusClose.recordsInv_tw_preserved records (write.count.trans same.1)
    (fun j ne => (write.other j ne).trans (same.2 j)) ⟨count, counted, index, read⟩
    write.at_row state keeps rowLe unaMax

/-- The live native tick supplies the donor row read and preserves its current
incarnation for the handoff that follows. -/
theorem live_timeWait_before_handoff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (state : row.state = .TimeWait)
    (notDue : isTimeWaitDue row (TcpLayerStepClock.effNow s now) = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (TcpLayerStepClock.effNow s now).val))
    (farRto : row.timers.retransmit = seq.FAR) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := form.clock l now
    let events := [CallsEv.clockTick t]
    let clock := TcpLayerStepClock.effNow s now
    let clocked := { s with clock := clock }
    ∃ ticked stepped, Tcp.step_clock mem s now = ok (clock, clocked) ∧
      Tcp.tick_row_for_take mem clocked i clock = ok (false, stepped) ∧
      stepped.clock = clock ∧ ActiveRowInc deviceMtu mem laws stepped cs (l ++ events) i ticked inc ∧
      TwPreserved row ticked clock ∧ TcpTopRel mem laws config key cookieKey deviceMtu stepped (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu stepped cs (l ++ events) ∧
      NotBeforeInv deviceMtu mem laws stepped cs (l ++ events) ∧ DueInv deviceMtu mem laws stepped cs (l ++ events) ∧
      (RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws stepped cs) ∧
      form.At t events ∧ OnTime form l events t t ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  intro form t events clock clocked
  have advanced := TcpLayerStepClock.step_clock_eq mem s now
  rw [TcpLayerStepClock.stepped_eq] at advanced
  have clockLe : s.clock.val ≤ clock.val := by
    rw [TcpLayerStepClock.effNow_val]
    exact Nat.le_max_right _ _
  have rowLe := (rel.clock_inv.row_now_le i row active.slot).trans clockLe
  obtain ⟨unaMax, _, _, keepAlive, idleEq, _, _⟩ :=
    timeWait_send_clean reads rows notBefore active state
  have idleFuture : ¬ (row.timers.idle.val < seq.FAR.val ∧ row.timers.idle.val ≤ clock.val) := by
    rw [idleEq]
    exact notIdle
  obtain ⟨count, counted, inside, read⟩ := active.slot
  have reports : row.reports.pending = true → clocked.reports_owed = true := by
    intro pending
    change s.reports_owed = true
    cases owed : s.reports_owed
    · rw [rel.host_queue.reports_owed_sound owed i row active.slot] at pending
      cases pending
    · rfl
  have advice : row.retrans.negative_advice_owed = true → clocked.advice_owed = true := by
    intro pending
    change s.advice_owed = true
    cases owed : s.advice_owed
    · rw [rel.host_queue.advice_owed_sound owed i row active.slot] at pending
      cases pending
    · rfl
  obtain ⟨ticked, rowStorage, tick, kept, _, _, _, _, _, _, _, countAfter, readAfter, otherAfter,
    back, write, storage, run⟩ :=
    tick_row_for_take_timeWait_live_spec mem laws clocked i row clock read state rowLe
      notDue idleFuture idleEq keepAlive farRto (timeWait_not_probing reads rows notBefore active state) reports advice
  subst rowStorage
  let stepped : Tcp M Bf Rn Rw Ow := { clocked with rows := back (some ticked) }
  obtain ⟨related, afterReads, afterRows, afterNotBefore, afterDue, afterRecords, atTime, onTime⟩ :=
    live_timeWait_tick_with_records now [] (by simp [tookBelow]) (by simp [tookAbove]) rfl rfl
      rel active.slot state ⟨rfl, fun _ => rfl⟩ write notDue notIdle farRto run kept
      reads rows notBefore due unaMax
  have tickedSlot : SlotSome mem stepped i ticked := ⟨count, countAfter.trans counted, inside, readAfter⟩
  have sameName : slotRecordId i ticked = slotRecordId i row := by
    unfold slotRecordId
    rw [kept.generation]
  have tickedLast : (cs (slotRecordId i ticked)).getLast? = some inc := sameName ▸ active.latest
  have tuple : HasFourTuple ticked.state := by rw [kept.state]; trivial
  obtain ⟨inc', last, matched, _⟩ := ((afterRows.slot_wf i ticked tickedSlot).connected tuple).matched
  have sameInc : inc' = inc := Option.some.inj (last.symm.trans tickedLast)
  subst inc'
  have tickedActive : ActiveRowInc deviceMtu mem laws stepped cs (l ++ events) i ticked inc :=
    ⟨tickedSlot, by rw [kept.state]; nofun, tickedLast, matched⟩
  exact ⟨ticked, stepped, advanced, tick, rfl, tickedActive, kept,
    by simpa only [List.append_nil] using related, afterReads, afterRows, afterNotBefore, afterDue,
    afterRecords, atTime, onTime, otherAfter⟩

#print axioms live_timeWait_tick_with_records

end TcpLayerTopCloseArriveTimeWait
