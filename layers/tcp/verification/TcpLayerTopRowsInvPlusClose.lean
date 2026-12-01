import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopCloseTwStay
import TcpLayerTopCloseTwFacts
import TcpLayerTopCloseArriveTwLeaves
import TcpLayerTopCloseArriveTwNoRoom
import TcpLayerTopCloseArriveReopen
import TcpLayerTopCloseArriveClosingHost
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArriveClosingArms
import TcpLayerTopCloseArriveClosingLastAck
import TcpLayerTopHandshakeSynSentDue
import TcpLayerTopRowDeferredOriginRx
import TcpLayerTopRowReadsFrame

/-! # Carried row records across Phase 3 close-arrival transitions

Lifts the Phase 3 close-arrival transitions onto the `RowRecords` / `LastRecords` /
`RecordsInv` / `RecordsStep` / `ArriveOblRecords` / `ArriveOblPlus` API:

1. **TIME-WAIT stay** (`TcpLayerTopCloseTwStay`, `TwStayRel`):
   * `twRowFacts_of_recordsInv`, `time_wait_stay_of_recordsInv`, `time_wait_stay_of_plus`,
     `time_wait_challenge_of_recordsInv`, `time_wait_challenge_of_plus`: discharges the
     `CloseArrivalInputs` TIME-WAIT row premises directly from `RecordsInv` / `TcpTopInvPlus`.
   * `rowRecovery_tw_stay`, `rowReads_tw_stay`, `rowRecords_tw_stay`, `lastRecords_tw_stay`,
     `recordsInv_tw_stay`: preserves `RowRecords`, `LastRecords` and `RecordsInv` across
     `TwStayRel` onto `extendLast inc (.entry (.received x m))`.

2. **TIME-WAIT leave / reset & due expiry** (`TcpLayerTopCloseArriveTwLeaves`, `TwResetRel`,
   `TcpLayerTopCloseArriveDue`):
   * `lastRecords_tw_reset`, `recordsInv_tw_reset`: `TwResetRel` leaves the slot `Closed`,
     closing `RecordsInv` via `recordsInv_gone`.
   * `time_wait_arrival_tick_records`: unconditional `RecordsStep` across the due TIME-WAIT
     arrival clock step and `tick_row_for_take` close.
   * `arrive_time_wait_due_records`, `arrive_time_wait_due_plus`: end-to-end
     `ArriveOblRecords` / `ArriveOblPlus` through the second-lookup listener, the CLOSED
     port, a consumed reset or an offered segment.
   * `recordsInv_listener_stay`: preserves `RecordsInv` when a second-lookup listener stays
     `Listen`.

3. **TIME-WAIT no-room** (`TcpLayerTopCloseArriveTwNoRoom`, `RestoreRow`, `restoredRow`):
   * `restoredRow_reads_fields`, `rowRecovery_tw_noRoom`, `rowReads_tw_noRoom`,
     `rowRecords_tw_noRoom`, `lastRecords_tw_noRoom`, `recordsInv_tw_noRoom`: preserves
     `RowRecords`, `LastRecords` and `RecordsInv` across the restored TIME-WAIT row and its
     queued `<RST>` (`rstInc inc x m tx more`).

4. **TIME-WAIT reopen -> SYN-RECEIVED** (`TcpLayerTopCloseArriveReopen`):
   * `savedEst_tw_reopen`: exercises `LastRecords.saved` and `savedEst_of_reopen_extendLast`
     to carry the TIME-WAIT RTT estimator into `c'.reopen.saved` against
     `pre ++ [extendLast inc (.entry (.received x_reop m)), cNew]`.
   * `reopen_from_time_wait_first_handoff`, `rowSackCong_tw_reopen`, `rowPathCong_tw_reopen`,
     `rowRecovery_tw_reopen`: unconditional SACK, path and loss-recovery records for the
     reopened `SYN-RECEIVED` row.
   * `rowReads_tw_reopen`, `rowRecords_tw_reopen`, `lastRecords_tw_reopen`,
     `recordsInv_tw_reopen`.

5. **CLOSING / LAST-ACK removal** (`Closing -> TimeWait`, `LastAck -> Closed`,
   `Closing`/`LastAck` reset -> `Closed`):
   * `lastRecords_lastAck_closed`, `recordsInv_lastAck_closed`, `lastAck_close_recordsStep`:
     `LAST-ACK -> CLOSED` on the ACK of our FIN via `recordsInv_gone`.
   * `recordsInv_arrive_reset`, `arrive_reset_recordsStep`, `recordsInv_closing_due_closed`:
     `CLOSING` / `LAST-ACK` reset or due-tick close -> `CLOSED` via `recordsInv_gone`.
   * `reopenKept_closing_to_timeWait`, `rowPathCong_closing_to_timeWait`,
     `rowSackCong_closing_to_timeWait`, `rowRecovery_closing_to_timeWait`,
     `rowReads_closing_to_timeWait`, `rowRecords_closing_to_timeWait`,
     `lastRecords_closing_to_timeWait`, `recordsInv_closing_to_timeWait`: carries `RowRecords`,
     `LastRecords` and `RecordsInv` across `CLOSING -> TIME-WAIT` (`TwEntered`) on the ACK of
     our FIN.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusTimers
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseTwStay
open TcpLayerTopCloseArriveTwNoRoom TcpLayerTopCloseArriveReopen
open TcpLayerTopCloseArriveClosingHost
open TcpLayerTopCloseArriveLastAckBurst (LastAckCloseRel)
open TcpLayerTopHandshakeConnRstStep (rstInc)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

/-! ## 1. TIME-WAIT stay (`TcpLayerTopCloseTwStay`, `TwStayRel`) -/

section TwStay
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TwRowFacts` directly from `RowsInv` and `RecordsInv`. -/
theorem twRowFacts_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (b : Bl)
    (hRows : RowsInv mem laws config key s cs l)
    (hRec : RecordsInv laws s cs) :
    TwRowFacts mem laws config key s l b where
  idle_off_probes := fun i row _ hsel htw _ => by
    obtain ⟨_, _, _, _, _, _, hact⟩ := hsel.active
    have h4t : HasFourTuple row.state := four_of_timeWait htw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connWf⟩ := hRows.slot_wf i row hact.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, hlast, _, _⟩ := connWf h4t
    exact ((hRec i row hact.1).last inc hlast).2.1.tw_probes_zero htw
  ecn_off_quiet := fun i row _ hsel htw hoff => by
    obtain ⟨_, _, _, _, _, _, hact⟩ := hsel.active
    have h4t : HasFourTuple row.state := four_of_timeWait htw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connWf⟩ := hRows.slot_wf i row hact.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, hlast, _, _⟩ := connWf h4t
    exact ((hRec i row hact.1).last inc hlast).2.1.ecn_off_quiet h4t hoff

/-- The `time_wait_stay` field of `CloseArrivalInputs` from `RowsInv` and `RecordsInv`. -/
theorem time_wait_stay_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {now : U64} {b : Bl}
    (hRows : RowsInv mem laws config key s cs l)
    (hRec : RecordsInv laws s cs) :
    ∀ i row hasFin, TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
      ∀ cs0 inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
        ActiveRowInc mem laws s cs0 l i row inc → TwStayRel row after clock inc rx →
          TcpLayerTopCloseArriveTimeWait.TwStayOpen row after inc rx :=
  TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts_of_recordsInv b hRows hRec)

/-- The `time_wait_stay` field of `CloseArrivalInputs` from `TcpTopInvPlus`. -/
theorem time_wait_stay_of_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    (H : TcpTopInvPlus mem laws config key s l h) :
    ∀ i row hasFin, TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
      ∀ cs0 inc (after : conn.Conn Bf Rn) (rx : Rx) (clock : U64),
        ActiveRowInc mem laws s cs0 l i row inc → TwStayRel row after clock inc rx →
          TcpLayerTopCloseArriveTimeWait.TwStayOpen row after inc rx := by
  obtain ⟨cs, _, hRowsPlus, _, _⟩ := H.witness
  exact time_wait_stay_of_recordsInv hRowsPlus.1 hRowsPlus.2

/-- The `time_wait_challenge` bound directly from `RecordsInv` (`RowReads.challenge_sync`). -/
theorem time_wait_challenge_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc : Inc Msg}
    (hRec : RecordsInv laws s cs) (hslot : SlotSome mem s i row)
    (htw : row.state = .TimeWait)
    (hcs : cs (slotRecordId i row) = pre ++ [inc]) :
    row.challenge.window_ms.val ≤ row.now.val ∧
    row.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key)
        inc.agreed (entries inc.log) row.challenge.window_ms.val := by
  have hlast : (cs (slotRecordId i row)).getLast? = some inc := by rw [hcs]; simp
  have hcsync := ((hRec i row hslot).last inc hlast).2.1.challenge_sync (four_of_timeWait htw)
  exact ⟨hcsync.1, hcsync.2 config.receive_bytes key⟩

/-- The `time_wait_challenge` bound directly from `TcpTopInvPlus`. -/
theorem time_wait_challenge_of_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (hslot : SlotSome mem s i row) (htw : row.state = .TimeWait) :
    ∃ cs pre inc,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
      RowsInvPlus mem laws config key s cs l ∧
      cs (slotRecordId i row) = pre ++ [inc] ∧
      row.challenge.window_ms.val ≤ row.now.val ∧
      row.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key)
          inc.agreed (entries inc.log) row.challenge.window_ms.val := by
  obtain ⟨cs, hR, hRowsPlus, _, _⟩ := H.witness
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connWf⟩ := hRowsPlus.1.slot_wf i row hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, _, _⟩ := connWf h4t
  have hne : cs (slotRecordId i row) ≠ [] := fun he => by rw [he] at hlast; simp at hlast
  have hcs : cs (slotRecordId i row) = (cs (slotRecordId i row)).dropLast ++ [inc] := by
    have h1 := (List.dropLast_append_getLast hne).symm
    rw [List.getLast?_eq_some_getLast hne] at hlast
    obtain rfl := Option.some.inj hlast
    exact h1
  obtain ⟨hw, hc⟩ := time_wait_challenge_of_recordsInv (config := config) (key := key)
    hRowsPlus.2 hslot htw hcs
  exact ⟨cs, _, inc, hR, hRowsPlus, hcs, hw, hc⟩

end TwStay

/-! ## 2. TIME-WAIT leave / reset & due expiry (`TcpLayerTopCloseArriveTwLeaves`, `TwResetRel`, `Due`) -/

section TwLeaves
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RecordsInv` preserved when a second-lookup listener stays in `Listen`. -/
theorem recordsInv_listener_stay {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {index : Usize} {row listener : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ index → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s index row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows index = ok (some listener))
    (hlisten : listener.state = .Listen)
    (cs'_other : ∀ n, n ≠ slotRecordId index row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hlisten]; exact id) cs'_other

/-- Unconditional `RecordsStep` across the due `TIME-WAIT` arrival clock step and
`tick_row_for_take` close (`TcpLayerTopCloseArriveDue.time_wait_arrival_tick`). -/
theorem time_wait_arrival_tick_records {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (deadline : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow s now) = true) :
    let clock := TcpLayerTopTimersChosen.effNow s now
    let steppedHost := TcpLayerTopTimersChosen.stepped s now
    ∃ after current events,
      Tcp.step_clock mem s now = ok (clock, steppedHost) ∧
      Tcp.tick_row_for_take mem steppedHost i clock = ok (true, after) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem steppedHost after i ∧
      SlotSome mem after i current ∧ current.state = .Closed ∧
      TcpTopRel mem laws config key after (l ++ events) h ∧
      RecordsStep mem laws config key s cs after (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At clock.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val := by
  dsimp only
  let clock := TcpLayerTopTimersChosen.effNow s now
  let steppedHost := TcpLayerTopTimersChosen.stepped s now
  let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  obtain ⟨state, hdl⟩ := (isTimeWaitDue_eq_true_iff row clock).mp deadline
  have reached : row.state = .TimeWait ∧
      ((row.timers.time_wait.val ≤ clock.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
        (clock = seq.FAR ∧ row.incarnation.tw_at_far = true)) :=
    ⟨state, hdl.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  obtain ⟨clockRun, sameRows, sameClock, clockTime, steppedRel, steppedReads,
    steppedRows, steppedNotBefore, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now rel hR hRows hNB hDue
  have steppedSlot : SlotSome mem steppedHost i row := by
    unfold SlotSome
    rw [show steppedHost.rows = s.rows from sameRows]
    exact slot
  obtain ⟨after, current, _, tickRun, frame, currentSlot, currentClosed, mutate, written, actual⟩ :=
    TcpLayerTopCloseArriveDue.time_wait_take_tick laws clock steppedSlot
      (steppedNotBefore.timers_wake_eq i row steppedSlot)
      ((isTimeWaitDue_eq_true_iff row clock).mpr ⟨state, hdl⟩)
  obtain ⟨tickEvents, kept, atTick, _, _, _, closed1, _, cs', reads', rows', nb', due', off', onTimeTick⟩ :=
    TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing
      steppedRel steppedReads steppedRows steppedNotBefore steppedDue sameClock
      steppedSlot mutate actual reached
  rw [← written] at kept rows' nb' due'
  rw [← clockTime] at atClock onTimeClock
  have hrecStep : RecordsStep mem laws config key s cs after (l ++ (clockEvents ++ tickEvents)) := by
    refine ⟨cs', ?_, ?_, ?_, ?_, fun hold => ?_⟩
    · simpa only [List.append_assoc] using reads'
    · simpa only [List.append_assoc] using rows'
    · simpa only [List.append_assoc] using nb'
    · simpa only [List.append_assoc] using due'
    · have holdStepped : RecordsInv laws steppedHost cs :=
        recordsInv_of_rows_eq hold sameRows
      have hrecAfter := recordsInv_write_gone holdStepped steppedSlot mutate
        (by rw [closed1]; exact id) off'
      rwa [← written] at hrecAfter
  refine ⟨after, current, clockEvents ++ tickEvents, clockRun, tickRun, frame,
    currentSlot, currentClosed, ?_, hrecStep, ?_, ?_⟩
  · simpa only [List.append_assoc] using kept
  · intro e member t timeOf
    rcases List.mem_append.mp member with before | later
    · exact atClock e before t timeOf
    · exact atTick e later t timeOf
  · intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)

/-- Offered full-queue due `TIME-WAIT` completion carrying `RecordsStep` (`ArriveOblRecords`). -/
theorem finish_time_wait_due_untaken_records
    {s after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record b)))
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, after))
    (kept : TcpTopRel mem laws config key after (l ++ events) h)
    (recStep : RecordsStep mem laws config key s cs after (l ++ events))
    (atTime : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    ArriveOblRecords mem laws config key s cs l h now b := by
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  have offered : TcpTopRel mem laws config key after (l ++ events) (h ++ [.offered b]) := by
    refine { kept with kept := { kept.kept with below := ?_, above := ?_, up := ?_, down := ?_ } }
    · simpa [tookBelow_append, tookBelow] using kept.kept.below
    · simpa [tookAbove_append, tookAbove] using kept.kept.above
    · simpa only [ups_append, show ups ([.offered b] : List LayerEv) = [] from rfl,
        List.append_nil] using kept.kept.up
    · simpa only [downs_append, show downs ([.offered b] : List LayerEv) = [] from rfl,
        List.append_nil] using kept.kept.down
  exact ⟨.Done, after, arrived, trivial,
    Or.inr ⟨rfl, prepare positive, control, events, ⟨offered, recStep⟩, atTime, onTime⟩⟩

/-- A due TIME-WAIT arrival whose second take continues on the ticked host `after`: the
tick's records step to `(after, cs')` and the continuation's kept rows at `cs'` give the
arrival's obligation at the witness `cs`. -/
theorem finish_time_wait_due_after_records
    {s after next : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l events suffix : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (clock : U64)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, next))
    (recs : RecordsInv laws s cs → RecordsInv laws after cs')
    (same : TcpLayerTopArriveOver.RowsSameAt mem laws config key after cs' next
      (l ++ events ++ suffix) (h ++ [.below b]))
    (atTime : (tcpHostForm config.receive_bytes key).At clock.val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (later : (tcpHostForm config.receive_bytes key).At clock.val suffix)
    (laterOn : OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix
      clock.val clock.val) :
    ArriveOblRecords mem laws config key s cs l h now b := by
  obtain ⟨rel', count, rowsEq, reads, rows, notBefore, due⟩ := same
  refine ⟨.Done, next, arrived, trivial, .inl ⟨events ++ suffix,
    ⟨?_, cs', ?_, ?_, ?_, ?_, fun hold => recordsInv_of_rows (recs hold) count rowsEq⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · simpa only [answer, List.append_assoc] using rel'
  · simpa only [List.append_assoc] using reads
  · simpa only [List.append_assoc] using rows
  · simpa only [List.append_assoc] using notBefore
  · simpa only [List.append_assoc] using due
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with early | late
    · exact atTime event early time recorded
    · exact later event late time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using laterOn (onTime recoverable)
  · intro impossible
    cases impossible
  · intro x impossible
    cases impossible

/-- Compose the timeout and listener records steps with their arrival logs. -/
private theorem finish_time_wait_due_listener_records
    {s after : Tcp M Bf Rn Rw Ow} {cs middle : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv} {now clock : U64} {b : Bl}
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (recordsMiddle : RecordsInv laws s cs → RecordsInv laws after middle)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (listenerRun : ∃ final suffix, (tcpTakes mem).arrive s now b = ok (.Done, final) ∧
      TcpTopRel mem laws config key final (l ++ events ++ suffix) (h ++ .below b :: answer .Done) ∧
      (tcpHostForm config.receive_bytes key).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key after middle final (l ++ events ++ suffix)) :
    ArriveOblRecords mem laws config key s cs l h now b := by
  obtain ⟨next, suffix, arrived, related, atTime, onTime, finalRecords⟩ := listenerRun
  obtain ⟨final, reads, rows, notBefore, due, records⟩ := finalRecords
  refine ⟨.Done, next, arrived, trivial, .inl ⟨events ++ suffix,
    ⟨?_, final, ?_, ?_, ?_, ?_, fun hold => records (recordsMiddle hold)⟩, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [answer, List.append_assoc] using related
  · simpa only [List.append_assoc] using reads
  · simpa only [List.append_assoc] using rows
  · simpa only [List.append_assoc] using notBefore
  · simpa only [List.append_assoc] using due
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact priorAt event earlier time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  · intro impossible
    cases impossible
  · intro x impossible
    cases impossible

/-- The ignored segment after TIME-WAIT expiry preserves the listener records. -/
theorem finish_time_wait_due_listener_ignored_records
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8))
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (tickRecords : RecordsStep mem laws config key s cs after (l ++ events))
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) := by
  refine TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored_cases now clock proto dg
    addresses network data syns decode segment admitted unicast advance find tick next slot listens
    ignore clockAfter prior publicRun ?_
  intro back arriving mutate pair inputLocal accepted eligible ignores below arrived
  obtain ⟨middle, readMiddle, rowsMiddle, nbMiddle, dueMiddle, recordsMiddle⟩ := tickRecords
  obtain ⟨suffix, related, atTime, onTime, finalRecords⟩ :=
    TcpLayerTopRowsInvPlusArrive.observe_listener_ignored_segment_with clock proto dg prior
      clockAfter slot listens mutate network next pair inputLocal accepted eligible ignores below
      readMiddle rowsMiddle nbMiddle dueMiddle
  exact finish_time_wait_due_listener_records clockBefore recordsMiddle priorAt priorOnTime
    ⟨_, suffix, arrived, related, atTime, onTime, finalRecords⟩

/-- After the actual timeout, carry records through the second lookup's listener,
CLOSED port, consumed reset or offered segment. -/
theorem arrive_time_wait_due_records
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow s now) = true)
    (unicast : DestinationUnicast b)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    ArriveOblRecords mem laws config key s cs l h now b := by
  have state := ((isTimeWaitDue_eq_true_iff row (TcpLayerTopTimersChosen.effNow s now)).mp deadline).1
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, data,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := dgCeBit dg
  have readCe : ce_of net dg = ok ce := ce_of_eq_dgCeBit addresses network
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    .inl (by rw [state]; trivial)
  obtain ⟨rows, same, raw⟩ :=
    TcpLayerTopCloseArriveUntaken.take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now
      decode find slot fin closing
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem start s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2⟩
  have startRel : TcpTopRel mem laws config key start l h :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv eqStart rel
  have startRows : RowsInv mem laws config key start cs l :=
    TcpLayerTopHandshakeSynSentDue.rowsInv_of_rowsEquiv eqStart hRows
  have startNB : NotBeforeInv mem laws start cs l :=
    TcpLayerTopHandshakeSynSentDue.notBeforeInv_of_rowsEquiv eqStart hNB
  have startDue : DueInv mem laws start cs l :=
    TcpLayerTopHandshakeSynSentDue.dueInv_of_rowsEquiv eqStart hDue
  have startSlot : SlotSome mem start i row := by
    obtain ⟨cnt, hcnt, hlt, hr⟩ := slot
    exact ⟨cnt, same.1.trans hcnt, hlt, (same.2 i).trans hr⟩
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopCloseArriveUntaken.find_for_congr_ok mem same net _ _ find
  have publicRun : ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro r after run
    have rerun : Tcp.take_general mem { s with clock := TcpLayerTopTimersChosen.effNow s now, rows := rows }
        net bytes sy ce (TcpLayerTopTimersChosen.effNow s now) =
        Tcp.take_general mem start net bytes sy ce now := by
      unfold Tcp.take_general Tcp.step_clock
      by_cases later : now > s.clock
      · have notLater : ¬ now > now := Nat.lt_irrefl _
        simp only [TcpLayerTopTimersChosen.effNow, later, ↓reduceIte, notLater, start, bind_ok, uncurry_apply_pair]
      · simp only [TcpLayerTopTimersChosen.effNow, later, ↓reduceIte, lt_irrefl, start, bind_ok, uncurry_apply_pair]
    rw [input]
    exact TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s after now proto dg
      addresses network data syns readCe (raw.trans (rerun.trans run))
      (unicast _ _ _ _ _ input addresses network)
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨seg, segment, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have keepSegment : syn_ignored seg.flags sy net = ok false := by rw [flags]; exact keep
  have rowsSame : (TcpLayerTopTimersChosen.stepped start now).rows = start.rows := by
    unfold TcpLayerTopTimersChosen.stepped
    split <;> rfl
  have findBefore : Tcp.find_for mem (TcpLayerTopTimersChosen.stepped start now) net
      decoded.fields.source_port decoded.fields.destination_port = ok (some i) := by
    unfold Tcp.find_for at found ⊢
    rwa [rowsSame]
  have deadlineStart : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow start now) = true := deadline
  obtain ⟨after, current, events, step, tick, frame, currentSlot, closed, kept, recStepStart, atTime, onTime⟩ :=
    time_wait_arrival_tick_records now startRel hR startRows startNB startDue startSlot deadlineStart
  have recStep : RecordsStep mem laws config key s cs after (l ++ events) := by
    obtain ⟨cs', r1, r2, r3, r4, hrec⟩ := recStepStart
    exact ⟨cs', r1, r2, r3, r4, fun hold =>
      hrec (recordsInv_of_rows hold same.1 same.2)⟩
  have afterClock : after.clock = TcpLayerTopTimersChosen.effNow start now :=
    frame.clock.trans (TcpLayerTopTimersChosen.stepped_clock start now)
  have sameLen : after.owed_len = s.owed_len := by
    rw [frame.owed_len]
    unfold TcpLayerTopTimersChosen.stepped
    split <;> rfl
  have sameOwed : after.owed = s.owed := by
    rw [frame.owed]
    unfold TcpLayerTopTimersChosen.stepped
    split <;> rfl
  have clockBefore : (TcpLayerTopTimersChosen.effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after i current true net
    decoded.fields.source_port decoded.fields.destination_port currentSlot with next | ⟨_, noMatch⟩
  · obtain ⟨index, listener, listenerSlot, foundNext⟩ := next
    have steppedSlot : SlotSome mem (TcpLayerTopTimersChosen.stepped start now) i row := by
      unfold SlotSome; rwa [rowsSame]
    obtain ⟨_, _, _, _, _, _, steppedRows, _, _, _, _⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel hR startRows startNB startDue
    obtain ⟨_, listening⟩ := TcpLayerTopCloseArriveDue.time_wait_next_listener
      steppedRows frame steppedSlot state currentSlot closed listenerSlot findBefore foundNext
    let clock := TcpLayerTopTimersChosen.effNow start now
    have broadcastFree := unicast _ _ _ _ _ input addresses network
    have publicTransport : ∀ r final, Tcp.take_general mem start net bytes sy ce now = ok (r, final) →
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
      intro r final took
      simpa only [input] using publicRun r final took
    rw [input]
    refine TcpLayerTopCloseArriveTwLeaves.dispatch_listener_after_timeout (laws := laws)
      now clock sy ce step decode segment keepSegment findBefore tick foundNext listenerSlot
      listening kept.clock_inv.owed_len_le ?_ ?_ ?_ ?_ ?_
    · intro ignore
      exact finish_time_wait_due_listener_ignored_records now clock proto dg addresses network data
        syns decode segment keepSegment broadcastFree step findBefore tick foundNext listenerSlot
        listening ignore afterClock clockBefore kept atTime onTime recStep publicTransport
    · intro noRst fullAfter took
      have full : s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
        rw [← sameLen, ← sameOwed]
        exact fullAfter
      have control := TcpLayerTopCloseArriveTwLeaves.due_control (h := h) (proto := proto)
        startRel state addresses network data decode segment found startSlot (by simp [noRst])
      exact finish_time_wait_due_untaken_records now _ rel full prepare control
        (publicTransport _ _ took) kept recStep
        (by rw [← clockBefore]; exact atTime) (by rw [← clockBefore]; exact onTime)
    · intro noRst ackSet room
      obtain ⟨middle, reads, rows, nb, due, recs⟩ := recStep
      exact finish_time_wait_due_listener_records clockBefore recs atTime onTime
        (TcpLayerTopCloseArriveTwListener.listener_reset_ack_after_timeout now clock proto dg
          addresses network data syns decode segment keepSegment broadcastFree step findBefore
          tick foundNext listenerSlot listening noRst ackSet room afterClock kept publicTransport
          reads rows nb due)
    · intro noRst noAck synSet usable
      obtain ⟨middle, reads, rows, nb, due, recs⟩ := recStep
      exact finish_time_wait_due_listener_records clockBefore recs atTime onTime
        (TcpLayerTopCloseArriveTwListener.listener_accept_after_timeout now clock proto dg
          addresses network data syns decode segment keepSegment broadcastFree step findBefore
          tick foundNext listenerSlot listening noRst noAck synSet usable afterClock kept
          publicTransport reads rows nb due)
    · intro noRst noAck synSet rejected room
      obtain ⟨middle, reads, rows, nb, due, recs⟩ := recStep
      have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
        fun _ _ _ _ matched => matched.settings_reads.1
      exact finish_time_wait_due_listener_records clockBefore recs atTime onTime
        (TcpLayerTopCloseArriveTwListener.listener_zero_mss_after_timeout offerRead now clock
          proto dg addresses network data syns decode segment keepSegment broadcastFree step
          findBefore tick foundNext listenerSlot listening noRst noAck synSet rejected room
          afterClock kept publicTransport reads rows nb due)
  · obtain ⟨src', dst', net', bytes', sy', _, segIn, addresses', network', data', syns', _,
      inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
        TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
    rw [addresses] at addresses'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
    rw [network] at network'
    obtain rfl := Option.some.inj (Result.ok_injective network')
    rw [data] at data'
    obtain rfl := Result.ok_injective data'
    rw [syns] at syns'
    obtain rfl := Result.ok_injective syns'
    have unicastIn : segIn.facts.broadcastDestination = false :=
      broadcast.trans (unicast _ _ _ _ _ input addresses network)
    obtain ⟨wireSeg, wireReceived, header, _⟩ :=
      TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
    have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
      cases net <;> exact wireReceived
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases fullAfter : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · have full : s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
          rw [← sameLen, ← sameOwed]
          exact fullAfter
        have notRst := resetFlag
        obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        have untakenRun := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
          mem laws start (TcpLayerTopTimersChosen.stepped start now) after net bytes sy ce now
          (TcpLayerTopTimersChosen.effNow start now) decoded seg i present echo
          step decode segment keepSegment stamps findBefore tick noMatch).1 fullAfter notRst
        have arrived := publicRun .Untaken after untakenRun
        have control := TcpLayerTopCloseArriveTwLeaves.due_control (h := h) (proto := proto)
          startRel state addresses network data decode segment found startSlot notRst
        rw [← input] at control
        have clockEq := TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
        change (tcpHostForm config.receive_bytes key).At (TcpLayerTopTimersChosen.effNow s now).val events at atTime
        change OnTime (tcpHostForm config.receive_bytes key) l events
          (TcpLayerTopTimersChosen.effNow s now).val (TcpLayerTopTimersChosen.effNow s now).val at onTime
        rw [clockEq] at atTime onTime
        exact finish_time_wait_due_untaken_records now b rel full prepare control arrived kept recStep atTime onTime
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply fullAfter
            apply UScalar.eq_of_val_eq
            rw [Slice.len_val]
            exact same
          omega
        have stepAfter : Tcp.step_clock mem after (TcpLayerTopTimersChosen.effNow start now) = ok (TcpLayerTopTimersChosen.effNow start now, after) := by
          simpa only [TcpLayerTopTimersChosen.effNow, TcpLayerTopTimersChosen.stepped, afterClock,
            lt_irrefl, ↓reduceIte] using TcpLayerTopTimersChosen.step_clock_eq mem after (TcpLayerTopTimersChosen.effNow start now)
        have restart := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
          start (TcpLayerTopTimersChosen.stepped start now) after net bytes sy ce now (TcpLayerTopTimersChosen.effNow start now)
          decoded seg i step stepAfter decode segment keepSegment findBefore tick noMatch
          (.inl resetFlag)
        obtain ⟨cs', reads', rows', nb', due', recs⟩ := recStep
        obtain ⟨next, suffix, raw, same, later, laterOn⟩ :=
          TcpLayerTopRowsInvPlusArrive.arrive_transport_closed_with (TcpLayerTopTimersChosen.effNow start now) proto dg src dst net
            bytes sy ce segIn decoded wireSeg kept network decode syns keep noMatch roomAfter wire
            header inputBytes inputLocal unicastIn broadcast sourceValid pairNet below
            reads' rows' nb' due'
        have toCe : ∀ c : Bool,
            (if c then Tcp.take_with_ce mem after net bytes sy true (TcpLayerTopTimersChosen.effNow start now)
             else Tcp.take mem after net bytes sy (TcpLayerTopTimersChosen.effNow start now)) = ok (.Closed, next) →
            Tcp.take_with_ce mem after net bytes sy c (TcpLayerTopTimersChosen.effNow start now) = ok (.Closed, next) := by
          intro c run
          cases c <;> simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using run
        have took := toCe ce raw
        rw [TcpLayerTopCloseArriveUntaken.take_with_ce_no_match_eq mem after net bytes sy ce _
          decode noMatch] at took
        have arrived := publicRun .Closed next (restart.trans took)
        have suffixClock : (tcpHostForm config.receive_bytes key).clock (l ++ events) (TcpLayerTopTimersChosen.effNow start now) =
            (TcpLayerTopTimersChosen.effNow start now).val := by
          unfold Rfc.clock
          rw [← kept.clock_inv.clock_eq, afterClock, Nat.max_self]
        rw [suffixClock] at later laterOn
        rw [← input] at same
        exact finish_time_wait_due_after_records now b (TcpLayerTopTimersChosen.effNow start now) clockBefore arrived recs same
          atTime onTime later laterOn
    · obtain ⟨owed', view, raw⟩ :=
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws start
          (TcpLayerTopTimersChosen.stepped start now) after net bytes sy ce now (TcpLayerTopTimersChosen.effNow start now)
          decoded seg i step decode segment keepSegment findBefore tick noMatch resetFlag
      have arrived := publicRun .Closed { after with owed := owed' } raw
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [arrive_has_spec, resetFlag] at nativeRst
      have wireRst : wireSeg.header.flags.rst = true := by
        rw [header, ← flags]
        exact (Result.ok_injective nativeRst).symm
      obtain ⟨cs', reads', rows', nb', due', recs⟩ := recStep
      obtain ⟨suffix, same, later, laterOn⟩ :=
        TcpLayerTopRowsInvPlusArrive.observe_closed_port_reset_with (TcpLayerTopTimersChosen.effNow start now) proto dg kept afterClock
          view network noMatch wire (by rw [header]) (by rw [header]) wireRst inputBytes inputLocal
          unicastIn pairNet below reads' rows' nb' due'
      rw [← input] at same
      exact finish_time_wait_due_after_records now b (TcpLayerTopTimersChosen.effNow start now) clockBefore arrived recs same
        atTime onTime later laterOn

/-- A due TIME-WAIT arrival preserves the carried invariant. -/
theorem arrive_time_wait_due_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (H : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow s now) = true)
    (unicast : DestinationUnicast b)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    ArriveOblPlus mem laws config key s l h now b := by
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  exact TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 hRowsPlus.2)
    (arrive_time_wait_due_records now b H.toRel hR hRowsPlus.1 hNB hDue
      target deadline unicast prepare)

/-- A selected TIME-WAIT row carries its records through either expiry or the live take. -/
theorem arrive_time_wait_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (H : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
    (unicast : DestinationUnicast b)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    ArriveOblPlus mem laws config key s l h now b := by
  by_cases due : TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now
  · exact arrive_time_wait_due_plus now b H target due unicast prepare
  have selected := TcpLayerTopCloseArrivalRoute.selectedCloseArrival H.toRel target
    (four_of_timeWait state)
  have userTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if now > s.clock then now else s.clock).val) := by
    rw [TcpLayerTopCloseArrivalRoute.timeWaitUserTimeout selected state]
    exact fun expired => Nat.lt_irrefl _ expired.1
  obtain ⟨_, _, _, _, _, _, active⟩ := selected.active
  obtain ⟨cs, reads, rows, notBefore, hDue⟩ := H.witness
  have stayed := time_wait_stay_of_recordsInv (b := b) rows.1 rows.2
    i row hasFin selected state due
  have records := arrive_phase3_timeWait_live_records mem laws config key now b H.toRel
    target state (Bool.eq_false_of_not_eq_true due) userTimeout unicast
    (active.2.2.2.tw_retransmit_clear state)
    (fun _ _ matched => matched.2.2.2.settings_reads.1)
    prepare reads rows.1 notBefore hDue
    (fun _ matched => ⟨matched.2.2.2.settings_reads.2.1, matched.2.2.2.settings_reads.2.2,
      ((rows.reads matched.1 matched.2.2.1).challenge_sync (four_of_timeWait state)).2
        config.receive_bytes key⟩)
    stayed
  exact TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 rows.2) records

/-- `TcpLayerTopCloseArrivalRoute.arrive_close_transport` at a named witness: the group
discard keeps the row table at `cs` (`arrive_transport_group_records`), and the unicast
branch is given at the witness. -/
theorem arrive_close_transport_records
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (phase : IsPhase3Arrival mem s b)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (unicast : DestinationUnicast b → ArriveOblRecords mem laws config key s cs l h now b) :
    ArriveOblRecords mem laws config key s cs l h now b :=
  TcpLayerTopCloseArrivalRoute.arrive_close_transport_cases now b rel phase unicast
    fun eff proto dg src dst net bytes input seg routed effVal hostTime arrived group inputBytes
      inputLocal pairNet below received => by
      subst routed
      exact TcpLayerTopRowsInvPlusArrive.arrive_transport_group_records now eff proto dg src dst
        net bytes input seg rel effVal hostTime arrived group inputBytes inputLocal pairNet below
        received hR hRows hNB hDue

end TwLeaves


/-! ## 5. CLOSING / LAST-ACK removal (`LastAck -> Closed`, reset -> `Closed`, `Closing -> TimeWait`) -/

section ClosingLastAck
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ### 5a. `LAST-ACK -> CLOSED` on the ACK of our FIN -/

/-- `LastAckCloseRel` leaves the row `Closed`, so `LastRecords` holds vacuously against any log. -/
theorem lastRecords_lastAck_closed
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64} (L : List (Inc Msg))
    (hclose : LastAckCloseRel laws config i row c' now1) :
    LastRecords lwE c' L :=
  LastRecords.of_not_four (by rw [hclose.state]; exact id)

/-- `RecordsInv` preserved across `LAST-ACK -> CLOSED` (`LastAckCloseRel`) via `recordsInv_gone`. -/
theorem recordsInv_lastAck_closed {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s i row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some c'))
    (hclose : LastAckCloseRel laws config i row c' now1)
    (cs'_other : ∀ n, n ≠ slotRecordId i row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hclose.state]; exact id) cs'_other

/-- Lifts a `LAST-ACK -> CLOSED` witness tuple to `RecordsStep`. -/
theorem lastAck_close_recordsStep {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {i : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s i row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some c'))
    (hclose : LastAckCloseRel laws config i row c' now1)
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ slotRecordId i row → cs' n = cs n) :
    RecordsStep mem laws config key s cs s' l' :=
  recordsStep_of_tuple H (fun _ off hold =>
    recordsInv_lastAck_closed hold count other hslot at_row hclose off)

/-! ### 5b. `CLOSING` / `LAST-ACK` reset & due-tick close -> `CLOSED` -/

/-- `RecordsInv` preserved across an accepted `<RST>` closing slot `at_` (`row'.state = .Closed`)
via `recordsInv_gone`. -/
theorem recordsInv_arrive_reset {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hstate]; exact id) cs'_other

/-- Lifts an accepted `<RST>` (`arrive_reset_step_rel`) witness tuple to `RecordsStep`. -/
theorem arrive_reset_recordsStep {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed)
    (H : ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs' ∧
      RowsInv mem laws config key s' cs' l' ∧ NotBeforeInv mem laws s' cs' l' ∧
      DueInv mem laws s' cs' l' ∧ ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsStep mem laws config key s cs s' l' :=
  recordsStep_of_tuple H (fun _ off hold =>
    recordsInv_arrive_reset hold count other hslot at_row hstate off)

/-- `RecordsInv` preserved when `tick_row_for_take` closes a due `CLOSING` / `LAST-ACK` row
before the second lookup (`TickRowOut ... true s'`). -/
theorem recordsInv_closing_due_closed {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hold : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now true s')
    (hclosed : ∀ r, SlotSome mem s' at_ r → r.state = .Closed)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_out_gone hold hslot out
    (fun r hr => by rw [hclosed r hr]; exact id) cs'_other

/-! ### 5c. `CLOSING -> TIME-WAIT` on the ACK of our FIN (`TwEntered` / `close_go_procOut`) -/

/-- `ReopenKept` holds automatically for `CLOSING -> TIME-WAIT` (`c'.state = .TimeWait`). -/
theorem reopenKept_closing_to_timeWait {row c' : conn.Conn Bf Rn}
    (htw : c'.state = .TimeWait) :
    ReopenKept row c' :=
  ReopenKept.of_not_synReceived (by rw [htw]; exact conn.State.noConfusion)

/-- `RowPathCong` holds automatically for `CLOSING -> TIME-WAIT` (`RowPathCong.of_idle`). -/
theorem rowPathCong_closing_to_timeWait {c' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (htw : c'.state = .TimeWait) :
    RowPathCong c' inc' :=
  RowPathCong.of_idle (fun _ => htw)

/-- `RowSackCong` for `CLOSING -> TIME-WAIT` once our FIN is acknowledged
(`c'.send.una = c'.send.max` forces `c'.sacked.len.val = 0` via `RunsInv`; the ACK
to SND.MAX empties the SACK history, `sackedBlocks_ack_to_max`, and the reactions
after it are no arrival). -/
theorem rowSackCong_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)}
    (oldSack : RowSackCong lwE row inc) (four : HasFourTuple row.state)
    (hsacked : TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val)
    (huna_max : c'.send.una = c'.send.max)
    (hadv : row.send.una.val < row.send.max.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hreact : ∀ e ∈ es, Reaction e) :
    RowSackCong lwE c' inc' := by
  rw [huna_max] at hsacked
  refine RowSackCong.of_empty (runs_len_zero_of_eq hsacked) (fun _ => ?_)
  have hq : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t := fun e he t h => by
    rcases hreact e he with q | ⟨_, _, rfl⟩
    · exact q.2.1 t h
    · cases h
  have hr : ∀ e ∈ es, ∀ x' m', e = .received x' m' → x'.d.action ≠ .process :=
    fun e he x' m' h => by
      rcases hreact e he with q | ⟨_, _, rfl⟩
      · subst h
        rcases q.1 with h0 | ⟨_, h0⟩ <;> simp [Entry.event?] at h0
      · cases h
  rw [hag, hlog,
    show entries inc.log ++ Entry.received x m :: es = (entries inc.log ++ [Entry.received x m]) ++ es
      by simp,
    TcpLayerTopRowSack.sackedBlocks_append _ _ es hq hr]
  exact TcpLayerTopRowSackMerge.sackedBlocks_ack_to_max inc.agreed (entries inc.log) x m hadv
    (by omega) (fun blk hb => (oldSack.sack_right four blk hb).2) hu hu'
    ((TcpLayerTopRowSackMerge.sndState_nxt_snoc_rx _ _ _).symm.trans hnxt')

/-- `RowRecovery` across `CLOSING -> TIME-WAIT` when an in-range ACK advances `SND.UNA` to
`SND.MAX` (acknowledging our FIN) with reaction entries `es`. -/
theorem rowRecovery_closing_to_timeWait {row c' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : RowRecovery row inc)
    (hcl : row.state = .Closing)
    (htw : c'.state = .TimeWait)
    (hiss : c'.send.iss = row.send.iss)
    (hsmax : c'.send.max = row.send.max)
    (huna_max' : c'.send.una = row.send.max)
    (hadv : row.send.una.val < row.send.max.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hbefore_out : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true)
    (hrecover : c'.congestion.recover = row.congestion.recover ∨
      (c'.congestion.recover.val + 1 = row.send.max.val ∧
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val)))
    (hloss : (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      c'.congestion.recover.val + 1 = row.send.max.val)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hrtoEst : RtoEst c' inc')
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hreact : ∀ e ∈ es, Reaction e)
    (hresentEnd : c'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrecovery : c'.congestion.recovery ≠ .Timeout)
    (hstamps : c'.agreed.stamps = row.agreed.stamps)
    (hsample : row.agreed.stamps = .Off → row.karn.active = true → ∃ t r, Entry.rtt t r ∈ es) :
    RowRecovery c' inc' := by
  have h4t : HasFourTuple row.state := by rw [hcl]; trivial
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have hack_new : acksNew inc.agreed (proj (entries inc.log)) x = true := by
    unfold acksNew
    rw [hu, hu']
    exact closeLt32_ofNat hadv (by omega)
  have hdef1o : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none := by
    have hafter_none : earliestOutstanding inc.agreed
        (proj (entries inc.log ++ [.received x m])) = none := by
      rw [proj_snoc_received]
      exact earliestOutstanding_none_of_idle inc.agreed _ (hu'.trans hnxt'.symm)
    unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    cases hb : earliestOutstanding inc.agreed (proj (entries inc.log)) with
    | none => rw [hb] at hbefore_out; cases hbefore_out
    | some _ => simp [hafter_none]
  have hdef_snoco : ∀ tr e, Reaction e →
      deferredRtoOrigin inc.agreed (tr ++ [e]) = deferredRtoOrigin inc.agreed tr := by
    intro tr e hr
    rcases hr with hq | ⟨_, _, rfl⟩
    · exact deferredRtoOrigin_snoc_quiet inc.agreed tr e hq
    · unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine
    { newreno_sync := fun _ hsyn => by
        rw [hiss, hsmax] at hsyn
        obtain ⟨hold, holdNone⟩ := old.newreno_sync h4t hsyn
        rw [hsmax, huna_max']
        have hfinal := newRenoRecoveryEnd_append_reaction inc.agreed
          (entries inc.log ++ [.received x m]) es hreact
        rw [proj_snoc_received, hnxt'] at hfinal
        rw [← hag, ← hlog'] at hfinal
        have atMax : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
            some (UInt32.ofNat row.send.max.val) →
            c'.congestion.recover.val + 1 = row.send.max.val →
            (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
              e = UInt32.ofNat (c'.congestion.recover.val + 1) ∧
              row.send.max.val ≤ c'.congestion.recover.val + 1 ∧
              c'.congestion.recover.val + 1 ≤ row.send.max.val) ∧
            (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
              c'.congestion.recover.val + 1 < row.send.max.val) := by
          intro hend hr
          rw [hend, hr]
          refine ⟨(fun e he => ?_), (fun he => by cases he)⟩
          cases he
          exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
        rcases hfinal with hsame | ⟨hl, hmoved⟩
        swap
        · exact atMax hmoved (hloss hl hmoved)
        rcases hrecover with hr | ⟨hr, hend⟩
        swap
        · exact atMax hend hr
        rw [hr, hsame, hag, newRenoRecoveryEnd_snoc_received,
          ite_eq_left_of_eq_true _ _ (eq_true hack_new)]
        cases hb : newRenoRecoveryEnd inc.agreed (entries inc.log) with
        | none =>
          have := holdNone hb
          exact ⟨(fun e he => by cases he), (fun _ => by omega)⟩
        | some e0 =>
          dsimp only
          obtain ⟨hE, h1, h2⟩ := hold e0 hb
          by_cases hlt : lt32 e0 (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
            refine ⟨(fun e he => by cases he), (fun _ => ?_)⟩
            rw [hE, hu'] at hlt
            by_contra hge
            exact closeLt32_ofNat_le hlt (by omega) (by omega)
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
            refine ⟨(fun e he => ?_), (fun he => by cases he)⟩
            cases he
            refine ⟨hE, ?_, h2⟩
            by_contra hgt
            apply hlt
            rw [hE, hu']
            exact closeLt32_ofNat (by omega) (by omega)
      limited_sync := fun _ _ _ _ => by
        have hlim0 : limitedSent inc.agreed (entries inc.log ++ [.received x m]) = 0 := by
          unfold limitedSent
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [hack_new]
        have hlim : limitedSent inc'.agreed (entries inc'.log) = 0 := by
          rw [hag, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc (limitedSent inc.agreed)
            (limitedSent_snoc_reaction inc.agreed) _ es hreact, hlim0]
        rw [hlim]
        exact Nat.zero_le _
      retrans_origin_sync := fun _ hflt => by
        rw [huna_max', hsmax] at hflt
        exact absurd hflt (Nat.lt_irrefl _)
      rto_sync := fun _ hsyn rp hrp => by
        rw [hiss, hsmax] at hsyn
        rw [hag, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc _
          (rtoRecoveryPoint_snoc_reaction inc.agreed) _ es hreact,
          rtoRecoveryPoint_snoc_received, proj_snoc_received] at hrp
        cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
        | none => rw [hr0] at hrp; cases hrp
        | some r0 =>
          rw [hr0] at hrp
          dsimp only at hrp
          obtain ⟨hE, h1, h2⟩ := old.rto_sync h4t hsyn r0 hr0
          have hle : le32 r0 (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una = true := by
            rw [hE, hu']
            unfold le32
            by_cases heq : row.congestion.recover.val + 1 = row.send.max.val
            · rw [heq]; simp
            · rw [closeLt32_ofNat (by omega) (by omega), Bool.or_true]
          rw [hack_new, hle] at hrp
          simp at hrp
      handoff_sync := fun _ _ => by
        have hafter_none : earliestOutstanding inc.agreed
            (proj (entries inc.log ++ [.received x m])) = none := by
          rw [proj_snoc_received]
          exact earliestOutstanding_none_of_idle inc.agreed _ (hu'.trans hnxt'.symm)
        have hdef1 : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none := by
          unfold deferredRtoOrigin
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          cases hb : earliestOutstanding inc.agreed (proj (entries inc.log)) with
          | none => rw [hb] at hbefore_out; cases hbefore_out
          | some _ => simp [hafter_none]
        have hdef_snoc : ∀ tr e, Reaction e →
            deferredRtoOrigin inc.agreed (tr ++ [e]) = deferredRtoOrigin inc.agreed tr := by
          intro tr e hr
          rcases hr with hq | ⟨_, _, rfl⟩
          · exact deferredRtoOrigin_snoc_quiet inc.agreed tr e hq
          · unfold deferredRtoOrigin
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hdef' : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
          rw [hag, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc _ hdef_snoc _ es hreact, hdef1]
        rw [hhandoff]
        exact ⟨(fun h => by cases h), fun _ => hdef'⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [htw]; exact conn.State.noConfusion)
      karn_unsampled := by
        have notSent : ∀ e ∈ Entry.received x m :: es, ∀ z m', e ≠ .sent z m' := by
          intro e he z m' h'
          rcases List.mem_cons.mp he with rfl | h
          · cases h'
          · rcases hreact e h with hq | ⟨_, _, rfl⟩
            · exact hq.not_sent z m' h'
            · cases h'
        by_cases hk : row.agreed.stamps = .Off ∧ row.karn.active = true
        · obtain ⟨t, r, hm⟩ := hsample hk.1 hk.2
          exact karnUnsampled_of_settle hlog notSent
            ⟨_, List.mem_cons_of_mem _ hm, Or.inl ⟨t, r, rfl⟩⟩
        · exact karnUnsampled_of_old_idle old.karn_unsampled (fun _ => h4t) hstamps
            (fun _ off => by
              cases h : row.karn.active
              · rfl
              · exact absurd ⟨off, h⟩ hk)
            hag hlog notSent
      flight_cover := flightCover_of_idle (Nat.le_of_eq (by rw [hsmax, huna_max']))
      go_back := TcpLayerTopRowRecovery.GoBackCover.of_idle (Nat.le_of_eq (by rw [hsmax, huna_max']))
      go_back_pending := TcpLayerTopRowRecovery.GoBackPending.of_idle (Nat.le_of_eq (by rw [hsmax, huna_max']))
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by
        rw [hag, hlog', TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks inc.agreed)
          (TcpLayerTopRowRecovery.dupAcks_snoc_reaction inc.agreed) _ es hreact,
          TcpProtoSpec.dupAcks_snoc_received, hack_new]
        simp)
      resent_sync := ResentSync.of_idle (Nat.le_of_eq (by rw [hsmax, huna_max']))
        (by rw [hresentEnd, hsmax]; exact (old.resent_sync h4t).2.1)
        (by rw [hresentEnd, hsmax, hiss]; exact (old.resent_sync h4t).2.2.1)
        (by
          rw [hag, hlog']
          refine timerResentPosition_bit_append_reaction _ _ _ _ hreact ?_
          rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
          simp [hack_new])
        hrecovery
      rto_est_sync := hrtoEst
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by
          have htx_es : ∀ tr (es0 : List (Entry Msg)), (∀ e ∈ es0, Reaction e) →
              lastTextSendAt (tr ++ es0) = lastTextSendAt tr := by
            intro tr es0 hre
            induction es0 generalizing tr with
            | nil => simp
            | cons e rest ih =>
              rw [show tr ++ e :: rest = (tr ++ [e]) ++ rest by simp,
                ih (tr ++ [e]) (fun e' hm => hre e' (List.mem_cons_of_mem e hm))]
              rcases hre e List.mem_cons_self with hq | ⟨tl, yl, rfl⟩
              · simpa using lastTextSendAt_append_quiet tr [e] (by simpa using hq)
              · have hp : proj (tr ++ [.lossDetected tl yl]) = proj tr := by
                  unfold proj
                  rw [List.filterMap_append]
                  have hnil : List.filterMap (@Entry.event? Msg) [Entry.lossDetected tl yl] = [] := rfl
                  rw [hnil, List.append_nil]
                unfold lastTextSendAt
                rw [hp]
          rw [hlog', htx_es _ es hreact, lastTextSendAt_snoc_received] at ht0
          exact ht0))
      deferred_origin := fun _ => DeferredOriginRowInv.of_timeWait htw hhandoff (by
        rw [hag, hlog']
        exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_append_none inc.agreed _ es
          (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
            (old.deferred_origin h4t).syn_prefix_sync hdef1o)
          hdef1o (fun tr e he => hdef_snoco tr e (hreact e he)))
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [huna_max', hsmax] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [hhandoff] at hd; cases hd }

/-- `RowReads` across `CLOSING -> TIME-WAIT` (`TwEntered`). Note `c'.probes_unanswered = 0#u8`
follows from `heard` clearing `probes_unanswered` when `row.idle = .On`, and from
`old.ka_off_probes` when `row.idle = .Off` (`row.keep_alive_ms = seq.FAR`). -/
theorem rowReads_closing_to_timeWait {row c' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : RowReads row inc)
    (hcl : row.state = .Closing)
    (htw : c'.state = .TimeWait)
    (hprobes_on_or_off : c'.probes_unanswered = 0#u8 ∨
      (row.keep_alive_ms = seq.FAR ∧ c'.probes_unanswered = row.probes_unanswered))
    (hagreed_ecn : c'.agreed.ecn = row.agreed.ecn)
    (hshift : ShiftOff row → ShiftOff c')
    (hece_off : row.agreed.ecn = conn.Ecn.Off → c'.ecn.ece_owed = row.ecn.ece_owed)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hnow_le : row.now.val ≤ c'.now.val)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc'.agreed
            (entries inc'.log) c'.challenge.window_ms.val))
    (hprobe_seen : c'.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c'.probe_answered = row.probe_answered ∨
      (c'.probe_answered = .Yes → c'.retrans.probe_seen = true))
    (heff_probes : effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (huna_max : c'.send.una = c'.send.max)
    (hiss : c'.send.iss = row.send.iss) (hfin : c'.send.fin = row.send.fin)
    (hsmax : c'.send.max = row.send.max)
    (hfast : FastUnaLe c') (hcwnd : CwndLeLargest c') (hmss : MssPos c')
    (hfrl : FastRecoverLtRu c') (hrecovery : c'.congestion.recovery ≠ .Timeout) :
    RowReads c' inc' := by
  have h4t : HasFourTuple row.state := by rw [hcl]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hcl]; exact conn.State.noConfusion
  have hprobes0 : c'.probes_unanswered = 0#u8 := by
    rcases hprobes_on_or_off with hz | ⟨hka_far, hsame⟩
    · exact hz
    · rw [hsame]; exact old.ka_off_probes h4t hka_far
  -- The row is in TIME-WAIT: only the clauses TIME-WAIT leaves to prove.
  refine RowReads.of_states [.TimeWait] (state_mem_single htw) ?_
  states_rest
  case fin_past_iss =>
    exact finPastIss_of_same old.fin_past_iss (fun _ => h4t) hfin hiss hsmax
  case fast_una_le =>
    exact hfast
  case cwnd_le_largest =>
    exact hcwnd
  case mss_pos =>
    exact hmss
  case fast_recover_lt_ru =>
    exact hfrl
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprobes0
  case tw_probes_zero =>
    exact twProbesZero_of_zero hprobes0
  case ecn_off_quiet =>
    exact fun _ hoff => by
      rw [hagreed_ecn] at hoff
      rw [hece_off hoff]
      exact old.ecn_off_quiet h4t hoff
  case ecn_may_mark =>
    exact fun _ _ _ hon => by
      rw [hagreed_ecn] at hon
      exact hmay (old.ecn_may_mark h4t hnss
        (ecnMayMarkReady_of_not_synRecv (by rw [hcl]; exact conn.State.noConfusion)) hon)
  case tw_no_handoff =>
    exact twNoHandoff_of_none hhandoff
  case challenge_sync =>
      rcases hchal with hsame | hexact
      · intro _
        have hbase := challengeSync_of_append (row := row)
          (row' := { c' with incarnation.state := row.state })
          (es := .received x m :: es)
          old.challenge_sync rfl hnow_le hsame h4t
        rw [hag, hlog]
        exact hbase
      · intro _; exact hexact
  case probe_sync =>
    exact fun _ => by
      obtain ⟨hiff, hans0⟩ := old.probe_sync h4t
      refine ⟨?_, ?_⟩
      · show (c'.retrans.probe_seen = true ↔ effProbeAny inc'.agreed inc'.proto = true)
        rw [hprobe_seen, heff_probes]
        exact hiff
      · rcases hprobe_ans with hans_eq | hans_imp
        · rw [hans_eq, hprobe_seen]; exact hans0
        · exact hans_imp
  case shift_off =>
    exact hshift old.shift_off
  case rto_armed =>
    exact rtoArmed_of_una_eq_max huna_max
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout hrecovery

/-- Complete `RowRecords` producer across `CLOSING -> TIME-WAIT` (plugs directly into
`TcpLayerTopRowsInvPlusProc.arrive_process_step_records` alongside
`reopenKept_closing_to_timeWait`). -/
theorem rowRecords_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : RowRecords lwE row inc)
    (hcl : row.state = .Closing)
    (htw : c'.state = .TimeWait)
    (hsacked : TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val)
    (hiss : c'.send.iss = row.send.iss)
    (hsmax : c'.send.max = row.send.max)
    (huna_max' : c'.send.una = row.send.max)
    (hadv : row.send.una.val < row.send.max.val)
    (hflight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      UInt32.ofNat row.send.max.val)
    (hnxt' : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hbefore_out : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true)
    (hrecover : c'.congestion.recover = row.congestion.recover ∨
      (c'.congestion.recover.val + 1 = row.send.max.val ∧
        newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val)))
    (hloss : (∃ t y, Entry.lossDetected t y ∈ es) →
      newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (UInt32.ofNat row.send.max.val) →
      c'.congestion.recover.val + 1 = row.send.max.val)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hrtoEst : RtoEst c' inc')
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hprobes_on_or_off : c'.probes_unanswered = 0#u8 ∨
      (row.keep_alive_ms = seq.FAR ∧ c'.probes_unanswered = row.probes_unanswered))
    (hagreed_ecn : c'.agreed.ecn = row.agreed.ecn)
    (hshift : ShiftOff row → ShiftOff c')
    (hece_off : row.agreed.ecn = conn.Ecn.Off → c'.ecn.ece_owed = row.ecn.ece_owed)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true)
    (hnow_le : row.now.val ≤ c'.now.val)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc'.agreed
            (entries inc'.log) c'.challenge.window_ms.val))
    (hprobe_seen : c'.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c'.probe_answered = row.probe_answered ∨
      (c'.probe_answered = .Yes → c'.retrans.probe_seen = true))
    (heff_probes : effProbeAny inc'.agreed inc'.proto = effProbeAny inc.agreed inc.proto)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hreact : ∀ e ∈ es, Reaction e)
    (hresentEnd : c'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrecovery : c'.congestion.recovery ≠ .Timeout)
    (hfin : c'.send.fin = row.send.fin)
    (hfast : FastUnaLe c') (hcwnd : CwndLeLargest c') (hmss : MssPos c')
    (hfrl : FastRecoverLtRu c')
    (hstamps : c'.agreed.stamps = row.agreed.stamps)
    (hsample : row.agreed.stamps = .Off → row.karn.active = true → ∃ t r, Entry.rtt t r ∈ es) :
    RowRecords lwE c' inc' :=
  ⟨rowRecovery_closing_to_timeWait old.1 hcl htw hiss hsmax huna_max' hadv hflight
      hu hu' hnxt' hbefore_out hrecover hloss hhandoff hrtoEst hlast_send hag hlog hreact
      hresentEnd hrecovery hstamps hsample,
   rowReads_closing_to_timeWait old.2.1 hcl htw hprobes_on_or_off hagreed_ecn hshift hece_off
      hmay hhandoff hnow_le hchal hprobe_seen hprobe_ans heff_probes hag hlog
      (huna_max'.trans hsmax.symm) hiss hfin hsmax hfast hcwnd hmss hfrl hrecovery,
   rowPathCong_closing_to_timeWait htw,
   rowSackCong_closing_to_timeWait old.2.2.2 (by rw [hcl]; trivial) hsacked
      (huna_max'.trans hsmax.symm) hadv hflight hu hu' hnxt' hag hlog hreact⟩

/-- `LastRecords` across `CLOSING -> TIME-WAIT` onto `init ++ [inc']`. -/
theorem lastRecords_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (old : LastRecords lwE row (init ++ [inc]))
    (htw : c'.state = .TimeWait)
    (hrecords : RowRecords lwE row inc → RowRecords lwE c' inc') :
    LastRecords lwE c' (init ++ [inc']) :=
  old.of_snoc (reopenKept_closing_to_timeWait htw) hrecords

/-- `RecordsInv` preserved across a single-slot `CLOSING -> TIME-WAIT` step. -/
theorem recordsInv_closing_to_timeWait {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c'))
    (hgen : c'.generation = row.generation)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : c'.state = .TimeWait)
    (hrecords : RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) c' inc') :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row := recordId_of_generation hgen
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_closing_to_timeWait last htw hrecords

end ClosingLastAck

end TcpLayerTopRowsInvPlusClose

#print axioms TcpLayerTopRowsInvPlusClose.established_of_timeWait_row
#print axioms TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc
#print axioms TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_append
#print axioms TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq
#print axioms TcpLayerTopRowsInvPlusClose.twRowFacts_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_stay_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_stay_of_plus
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_challenge_of_recordsInv
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_challenge_of_plus
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_stay
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_reset
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_reset
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_listener_stay
#print axioms TcpLayerTopRowsInvPlusClose.time_wait_arrival_tick_records
#print axioms TcpLayerTopRowsInvPlusClose.finish_time_wait_due_untaken_records
#print axioms TcpLayerTopRowsInvPlusClose.finish_time_wait_due_after_records
#print axioms TcpLayerTopRowsInvPlusClose.arrive_time_wait_due_records
#print axioms TcpLayerTopRowsInvPlusClose.arrive_time_wait_due_plus
#print axioms TcpLayerTopRowsInvPlusClose.arrive_close_transport_records
#print axioms TcpLayerTopRowsInvPlusClose.restoredRow_reads_fields
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_noRoom
#print axioms TcpLayerTopRowsInvPlusClose.reopen_from_time_wait_first_handoff
#print axioms TcpLayerTopRowsInvPlusClose.reopen_from_time_wait_syn_window
#print axioms TcpLayerTopRowsInvPlusClose.savedEst_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowSackCong_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowPathCong_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_tw_reopen
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_lastAck_closed
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_lastAck_closed
#print axioms TcpLayerTopRowsInvPlusClose.lastAck_close_recordsStep
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_arrive_reset
#print axioms TcpLayerTopRowsInvPlusClose.arrive_reset_recordsStep
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_closing_due_closed
#print axioms TcpLayerTopRowsInvPlusClose.reopenKept_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowPathCong_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowSackCong_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowRecovery_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowReads_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.rowRecords_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.lastRecords_closing_to_timeWait
#print axioms TcpLayerTopRowsInvPlusClose.recordsInv_closing_to_timeWait
