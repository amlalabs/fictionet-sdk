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
   * `arrive_time_wait_due_full_queue_records`, `arrive_time_wait_due_full_queue_plus`:
     end-to-end `ArriveOblRecords` / `ArriveOblPlus` for a due TIME-WAIT arrival when the
     reset ring is full (either `.Done` offered with `RecordsStep` or second-lookup listener
     with `RecordsStep` on the ticked host).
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

/-- **Carried** `arrive_time_wait_due_full_queue`: a full reset ring leaves a non-reset input
offered with `ArriveOblRecords`, unless the second lookup selects a listener (in which case
`after` also carries `RecordsStep` from `(s, cs)`). -/
theorem arrive_time_wait_due_full_queue_records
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
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (noReset : ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    ArriveOblRecords mem laws config key s cs l h now b ∨
      ∃ rows after events index listener net sourcePort destinationPort,
        let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
        Tcp.tick_row_for_take mem (TcpLayerTopTimersChosen.stepped start now) i
          (TcpLayerTopTimersChosen.effNow start now) = ok (true, after) ∧
        TcpTopRel mem laws config key after (l ++ events) h ∧
        RecordsStep mem laws config key s cs after (l ++ events) ∧
        index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
        Tcp.find_for mem after net sourcePort destinationPort = ok (some index) := by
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
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after i current true net
    decoded.fields.source_port decoded.fields.destination_port currentSlot with next | ⟨_, noMatch⟩
  · obtain ⟨index, listener, listenerSlot, foundNext⟩ := next
    have steppedSlot : SlotSome mem (TcpLayerTopTimersChosen.stepped start now) i row := by
      unfold SlotSome; rwa [rowsSame]
    obtain ⟨_, _, _, _, _, _, steppedRows, _, _, _, _⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel hR startRows startNB startDue
    obtain ⟨different, listening⟩ := TcpLayerTopCloseArriveDue.time_wait_next_listener
      steppedRows frame steppedSlot state currentSlot closed listenerSlot findBefore foundNext
    exact .inr ⟨rows, after, events, index, listener, net, decoded.fields.source_port,
      decoded.fields.destination_port, tick, kept, recStep, different, listenerSlot, listening, foundNext⟩
  · have fullAfter : after.owed_len = Slice.len ((owedLaw laws).view after.owed) := by
      rw [frame.owed_len, frame.owed]
      unfold TcpLayerTopTimersChosen.stepped
      split <;> exact full
    have notRst := noReset proto dg net bytes decoded seg input data decode segment
    obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
    have untakenRun := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
      mem laws start (TcpLayerTopTimersChosen.stepped start now) after net bytes sy ce now
      (TcpLayerTopTimersChosen.effNow start now) decoded seg i present echo
      step decode segment keepSegment stamps findBefore tick noMatch).1 fullAfter notRst
    have arrived := publicRun .Untaken after untakenRun
    have four : HasFourTuple row.state := four_of_timeWait state
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connWf⟩ := hRows.slot_wf i row slot
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, last, matched, _⟩ := connWf four
    have active : ActiveRowInc mem laws s cs l i row inc :=
      ⟨slot, by rw [state]; exact conn.State.noConfusion, last, matched⟩
    have nonempty : cs (slotRecordId i row) ≠ [] := fun e => by rw [e] at last; cases last
    have splitCs : cs (slotRecordId i row) = (cs (slotRecordId i row)).dropLast ++ [inc] := by
      have h1 := (List.dropLast_append_getLast nonempty).symm
      rw [List.getLast?_eq_some_getLast nonempty] at last
      obtain rfl := Option.some.inj last
      exact h1
    obtain ⟨localPort, remotePort, directions⟩ :=
      TcpLayerTopCloseArriveUntaken.find_for_conn_ends mem s net decoded.fields.source_port
        decoded.fields.destination_port i row find slot four
    have reversed : TcpLayerTopCloseArriveUntaken.NetMatches net row.ends.network := by
      cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
        unfold TcpLayerTopCloseArriveUntaken.NetMatches at directions ⊢ <;>
        first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
    obtain ⟨_, _, _, addr0, readFamily, _, _, families⟩ :=
      TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
    rw [addresses] at addr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addr0)
    rw [network] at readFamily; obtain rfl := Option.some.inj (Result.ok_injective readFamily)
    obtain ⟨remote, local_, _⟩ := pair_addrs_and_network_of_match families reversed
    let pair := matched.pair_eq four
    obtain ⟨spec, received, header, _⟩ :=
      TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
    have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
      cases net <;> exact received
    have nativeRst := TcpLayerArrive.has_rst seg.flags
    rw [arrive_has_spec, notRst] at nativeRst
    have control := TcpLayerTopCloseArriveTimeWait.timeWait_controlOnly (h := h) (proto := proto)
      hR active splitCs state addresses network data (received_netSwap wire)
      (pair ▸ local_) (pair ▸ remote)
      (by rw [← pair, header]; unfold endsToPair; rw [localPort])
      (by rw [← pair, header]; unfold endsToPair; rw [remotePort])
      (by rw [header, ← flags]; exact (Result.ok_injective nativeRst).symm)
    rw [← input] at control
    have clockEq := TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
    change (tcpHostForm config.receive_bytes key).At (TcpLayerTopTimersChosen.effNow s now).val events at atTime
    change OnTime (tcpHostForm config.receive_bytes key) l events
      (TcpLayerTopTimersChosen.effNow s now).val (TcpLayerTopTimersChosen.effNow s now).val at onTime
    rw [clockEq] at atTime onTime
    exact .inl (finish_time_wait_due_untaken_records now b rel full prepare control arrived kept recStep atTime onTime)

/-- **Carried (`TcpTopInvPlus`)** `arrive_time_wait_due_full_queue`: either `ArriveOblPlus`
holds directly, or the second lookup after the due `TIME-WAIT` close selects a listener on
a `TcpTopInvPlus` host `after`. -/
theorem arrive_time_wait_due_full_queue_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (H : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : isTimeWaitDue row (TcpLayerTopTimersChosen.effNow s now) = true)
    (unicast : DestinationUnicast b)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (noReset : ∀ proto dg net bytes decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    ArriveOblPlus mem laws config key s l h now b ∨
      ∃ rows after events index listener net sourcePort destinationPort,
        let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
        Tcp.tick_row_for_take mem (TcpLayerTopTimersChosen.stepped start now) i
          (TcpLayerTopTimersChosen.effNow start now) = ok (true, after) ∧
        TcpTopInvPlus mem laws config key after (l ++ events) h ∧
        index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
        Tcp.find_for mem after net sourcePort destinationPort = ok (some index) := by
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  rcases arrive_time_wait_due_full_queue_records now b H.toRel hR hRowsPlus.1 hNB hDue
    target deadline unicast full prepare noReset with oblRec |
      ⟨rows, after, events, index, listener, net, sp, dp, tick, kept, recStep, diff, slot, lis, found⟩
  · exact .inl (TcpLayerTopArriveOver.ArriveOblOver.mono
      (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 hRowsPlus.2) oblRec)
  · exact .inr ⟨rows, after, events, index, listener, net, sp, dp, tick,
      TcpTopInvPlus.of_step kept recStep hRowsPlus.2, diff, slot, lis, found⟩

end TwLeaves

/-! ## 3. TIME-WAIT no-room (`TcpLayerTopCloseArriveTwNoRoom`, `RestoreRow`, `restoredRow`) -/

section TwNoRoom
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Field equalities and bounds on `restoredRow tentative live.incarnation mask` needed by
`RowRecords` beyond `RestoreRow`. -/
theorem restoredRow_reads_fields {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row live tentative : conn.Conn B E} {now1 : U64} {mask : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (pres : TwPreserved row live now1)
    (_facts : ReopenNativeFacts lwB live tentative decoded seg live.ends now1) :
    let c := TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow tentative live.incarnation mask
    c.retrans.first_handoff = row.retrans.first_handoff ∧
    c.retrans.probe_seen = row.retrans.probe_seen ∧
    c.probe_answered = row.probe_answered ∧
    c.ecn.ece_owed = row.ecn.ece_owed ∧
    c.karn = row.karn ∧
    c.challenge.window_ms = row.challenge.window_ms ∧
    c.challenge.count.val ≤ row.challenge.count.val ∧
    (live.probes_unanswered = 0#u8 → c.probes_unanswered = 0#u8) ∧
    (row.incarnation.last_send.val ≤ live.incarnation.last_send.val →
      row.incarnation.last_send.val ≤ c.incarnation.last_send.val) := by
  dsimp only [TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow,
    TcpLayerTopTimersTickRto.timeWaitRestoreRow]
  refine ⟨congrArg (·.first_handoff) pres.retrans, congrArg (·.probe_seen) pres.retrans,
    pres.probe_answered, pres.ecn_ece, pres.karn,
    congrArg (·.window_ms) pres.challenge, ?_, id, id⟩
  show (if live.incarnation.challenge.count > tentative.settings.challenge_limit
      then tentative.settings.challenge_limit else live.incarnation.challenge.count).val ≤
    row.challenge.count.val
  have hcnt : live.incarnation.challenge.count.val = row.challenge.count.val :=
    congrArg (fun ch => ch.count.val) pres.challenge
  by_cases hgt : live.incarnation.challenge.count > tentative.settings.challenge_limit
  · have hlt : tentative.settings.challenge_limit.val < live.incarnation.challenge.count.val := hgt
    simp only [hgt, ↓reduceIte]
    omega
  · simp only [hgt, ↓reduceIte]
    omega

/-- `entries (rstInc inc x m tx more).log` expands to `entries inc.log ++ [.received x m, .sent tx more]`. -/
theorem rstInc_entries (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    entries (rstInc inc x m tx more).log = entries inc.log ++ [.received x m, .sent tx more] := by
  unfold rstInc TcpLayerTopRecoverable.extendLast
  show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)])) =
    entries (inc.carried ++ inc.own) ++ [.received x m, .sent tx more]
  rw [← List.append_assoc, closeEntries_snoc_entry,
    ← List.append_assoc, closeEntries_snoc_entry, List.append_assoc]
  rfl

/-- `(rstInc inc x m tx more).proto` expands to `(inc.proto ++ [.received x]) ++ [.sent tx]`. -/
theorem rstInc_proto (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    (rstInc inc x m tx more).proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  change proj (entries (rstInc inc x m tx more).log) = _
  have hsplit : entries (rstInc inc x m tx more).log =
      (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [rstInc_entries]; simp
  rw [hsplit, proj_snoc_sent, proj_snoc_received]
  rfl

/-- `RowRecovery` preserved across `RestoreRow row c` and `rstInc inc x m tx more`
(`TIME-WAIT` no-room `<RST>` reply). -/
theorem rowRecovery_tw_noRoom {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowRecovery row inc)
    (oldHandoff : row.state = .TimeWait → row.retrans.first_handoff = .None)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = []) :
    RowRecovery c (rstInc inc x m tx more) := by
  let inc2 := rstInc inc x m tx more
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hag : inc2.agreed = inc.agreed := rfl
  have hent12 : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [rstInc_entries]; simp
  have hsnd_rx : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess inc.agreed (proj (entries inc.log)) x hx_ne
  have hidle_p : (sndState inc.agreed (proj (entries inc.log))).una =
      (sndState inc.agreed (proj (entries inc.log))).nxt := by
    change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
    rw [hu, hnxt, huna_max]
  have hu_rx : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      (sndState inc.agreed (proj (entries inc.log))).una := by
    rw [hsnd_rx]
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false :=
    acksNew_false_of_una_eq inc.agreed _ x hu_rx
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false :=
    isDuplicateAck_false_of_idle inc.agreed _ x hidle_p
  have hnot_syn : tx.seg.isSyn = false := by simp [Segment.isSyn, htx_syn]
  refine
    { newreno_sync := fun _ hsyn => by
        rw [R.send] at hsyn
        have hnre1 : newRenoRecoveryEnd inc.agreed (entries inc.log ++ [.received x m]) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]; simp
        have hnre2 : newRenoRecoveryEnd inc2.agreed (entries inc2.log) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [hag, hent12, newRenoRecoveryEnd_snoc_sent, hnot_syn, Bool.and_false]
          simp [hnre1]
        rw [hnre2, R.congestion, R.send]
        exact old.newreno_sync h4t hsyn
      limited_sync := fun _ _ hep hdup => by
        have hlim : limitedSent inc2.agreed (entries inc2.log) =
            limitedSent inc.agreed (entries inc.log) := by
          rw [hag, hent12, limitedSent_snoc_sent_empty _ _ tx more htx_data,
            limitedSent_snoc_received_old inc.agreed _ x m hno_ack]
        have hlep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          rwa [hag, hent12, lossEpisode_fst_snoc_sent,
            lossEpisode_fst_snoc_received_old inc.agreed _ x m hno_ack] at hep
        have hda : dupAcks inc.agreed (entries inc.log) < 3 := by
          rwa [hag, hent12, dupAcks_snoc_sent,
            dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu_rx] at hdup
        rw [hlim, R.send_cold]
        exact old.limited_sync h4t hest hlep hda
      retrans_origin_sync := fun _ hflt => by
        rw [R.send, huna_max] at hflt
        exact absurd hflt (Nat.lt_irrefl _)
      rto_sync := fun _ hsyn rp hrp => by
        rw [R.send] at hsyn
        have hrto2 : rtoRecoveryPoint inc2.agreed (entries inc2.log) =
            rtoRecoveryPoint inc.agreed (entries inc.log) := by
          rw [hag, hent12, rtoRecoveryPoint_snoc_sent, rtoRecoveryPoint_snoc_received, hno_ack]
          cases rtoRecoveryPoint inc.agreed (entries inc.log) <;> simp
        rw [hrto2] at hrp
        rw [R.congestion, R.send]
        exact old.rto_sync h4t hsyn rp hrp
      handoff_sync := fun _ _ => by
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hfh' : c.retrans.first_handoff = .None := hhandoff.trans hfh0
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.handoff_sync h4t huna_max).2 hfh0
        have hdef2 : deferredRtoOrigin inc2.agreed (entries inc2.log) = none := by
          rw [hag, hent12, deferredRtoOrigin_snoc_sent]
          exact deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p) hdef0
        rw [hfh']
        exact ⟨(fun h => by cases h), fun _ => hdef2⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [R.state]; exact conn.State.noConfusion)
      karn_before := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2 _ => by
        rw [R.send, huna_max] at hy1; rw [R.send] at hy2; omega
      karn_after := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2 _ => by
        rw [R.send, huna_max] at hy1; rw [R.send] at hy2; omega
      rto_est_sync := rtoEst_of_same old.rto_est_sync (fun _ => h4t) R.rtt
        (by rw [hag, rstInc_entries, rtoAfter_estimate_append _ _ _ _
              (fun e he => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl <;> exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)])
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by
          rw [hent12, lastTextSendAt_snoc_sent_empty _ tx more htx_data,
            lastTextSendAt_snoc_received] at ht0
          exact ht0))
      deferred_origin := fun _ =>
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hdef1 : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none :=
          deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
            ((old.handoff_sync h4t huna_max).2 hfh0)
        DeferredOriginRowInv.of_timeWait
          (by first | exact R.state.trans htw | exact R.state)
          (hhandoff.trans hfh0)
          (by
            rw [hag, hent12]
            exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
              (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
                (old.deferred_origin h4t).syn_prefix_sync hdef1)
              (by rw [deferredRtoOrigin_snoc_sent]; exact hdef1))
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [R.send, huna_max] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [hhandoff, oldHandoff htw] at hd; cases hd }

/-- `RowReads` preserved across `RestoreRow row c` and `rstInc inc x m tx more`
(`TIME-WAIT` no-room `<RST>` reply). -/
theorem rowReads_tw_noRoom {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowReads row inc)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (huna_max : row.send.una = row.send.max) :
    RowReads c (rstInc inc x m tx more) := by
  let inc2 := rstInc inc x m tx more
  have hst_eq : c.state = row.state := R.state.trans htw.symm
  have hag : inc2.agreed = inc.agreed := rfl
  have hent : entries inc2.log = entries inc.log ++ [.received x m, .sent tx more] :=
    rstInc_entries inc x m tx more
  have hproto : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] :=
    rstInc_proto inc x m tx more
  have hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark inc2.proto = true := by
    intro hm
    have hm1 : TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = TcpProtoSpec.ecnMayMark inc.proto :=
      (TcpLayerTopDataArriveRfcCore.ecn_observers_snoc_nonProcess inc.agreed inc.proto x hx_ne hnc).2.1
    rw [hproto]
    refine ecnMayMark_append (inc.proto ++ [.received x]) [.sent tx] ?_
      (fun e he => ⟨tx, List.mem_singleton.mp he⟩) (hm1.trans hm)
    intro y hy
    simp [txs, Event.tx?] at hy
    subst hy
    simp [Segment.isSyn, htx_syn]
  have hchal_base := challengeSync_of_append (row := row)
    (row' := { c with incarnation.challenge := row.challenge })
    (es := [.received x m, .sent tx more])
    old.challenge_sync hst_eq R.now_le rfl
  have notSynRecv : c.state ≠ .SynReceived := by rw [R.state]; exact conn.State.noConfusion
  obtain ⟨wnd, marker⟩ := unsent_of_not (Or.inl notSynRecv)
  refine
    { ka_off_probes := kaOffProbes_of_zero hprobes0
      tw_probes_zero := twProbesZero_of_zero hprobes0
      ecn_off_quiet := ecnOffQuiet_of_same old.ecn_off_quiet hst_eq
        (by rw [R.agreed]) hece
      ecn_may_mark := ecnMayMark_of_mono old.ecn_may_mark hst_eq
        (by rw [R.agreed])
        (fun _ => ecnMayMarkReady_of_not_synRecv (by rw [htw]; exact conn.State.noConfusion)) hmay
      tw_no_handoff := twNoHandoff_of_same old.tw_no_handoff hst_eq hhandoff
      challenge_sync := fun four => by
        obtain ⟨hw, hc⟩ := hchal_base four
        refine ⟨by rw [hchal_win]; exact hw, fun rb k => ?_⟩
        rw [hag, hent, hchal_win]
        exact Nat.le_trans hchal_cnt (hc rb k)
      syn_sent := synSent_of_not_synSent (by rw [R.state]; exact conn.State.noConfusion)
      probe_sync := probeSync_of_same old.probe_sync hst_eq hprobe_seen hprobe_ans
        (by rw [hag, hproto, effProbeAny_snoc_sent_nonProbe _ _ tx
              (isEffProbe_false_of_empty _ _ tx.seg htx_data),
              effProbeAny_snoc_received])
      crossing_taken := crossingTaken_of_not_synRecv notSynRecv
      crossing_awaited := crossingAwaited_of_not_synRecv notSynRecv
      unsent_wnd := wnd
      unsent_crossing := marker
      awaited_syns := awaitedSyns_of_not_synRecv notSynRecv
      reopened_settled := reopenedSettled_of_not_synRecv notSynRecv
      fin_ack_owed := finAckOwed_of_tw (hst_eq.trans htw)
      awaited_fresh := awaitedFresh_of_not_synRecv notSynRecv
      synrecv_max := synRecvMaxLe_of_not_synRecv notSynRecv
      awaited_open := awaitedOpen_of_not_synRecv notSynRecv
      awaited_quiet := awaitedQuiet_of_not_synRecv notSynRecv
      syn_unseen := synUnseen_of_tw (hst_eq.trans htw)
      synack_head := synackHead_of_tw (hst_eq.trans htw)
      shift_off := shiftOff_of_same old.shift_off hst_eq
        (by rw [R.agreed]) (by rw [R.agreed])
      closing_no_text := closingNoText_of_not_closing (by rw [R.state]; exact conn.State.noConfusion)
      synack_ack := synAckAck_of_tw (hst_eq.trans htw)
      seat_reads := seatReads_of_tw (hst_eq.trans htw)
      syn_recv_fresh := synRecvFresh_of_not_synRecv notSynRecv
      rto_armed := rtoArmed_of_una_eq_max (by rw [R.send]; exact huna_max) }

/-- `RowRecords` preserved across `RestoreRow row c` and `rstInc inc x m tx more`. -/
theorem rowRecords_tw_noRoom
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = []) :
    RowRecords lwE c (rstInc inc x m tx more) :=
  ⟨rowRecovery_tw_noRoom old.1 old.2.1.tw_no_handoff htw R hest hhandoff hlast_send
      huna_max hu hnxt hx_ne htx_syn htx_data,
   rowReads_tw_noRoom old.2.1 htw R hprobes0 hhandoff hprobe_seen hprobe_ans hece
      hchal_win hchal_cnt hx_ne hnc htx_syn htx_data huna_max,
   RowPathCong.of_idle (fun _ => R.state),
   RowSackCong.of_empty (by rw [R.sacked]; rfl)⟩

/-- `LastRecords` preserved across `RestoreRow row c` onto `init ++ [rstInc inc x m tx more]`. -/
theorem lastRecords_tw_noRoom
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : LastRecords lwE row (init ++ [inc]))
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = []) :
    LastRecords lwE c (init ++ [rstInc inc x m tx more]) :=
  old.of_snoc
    (ReopenKept.of_not_synReceived (by rw [R.state]; exact conn.State.noConfusion))
    (fun r => rowRecords_tw_noRoom r htw R hest hprobes0 hhandoff hprobe_seen hprobe_ans hece
      hlast_send hchal_win hchal_cnt huna_max hu hnxt hx_ne hnc htx_syn htx_data)

/-- `RecordsInv` preserved across a single-slot `TIME-WAIT` no-room restore step. -/
theorem recordsInv_tw_noRoom {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c))
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [rstInc inc x m tx more])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = []) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c = slotRecordId at_ row :=
    recordId_of_generation R.generation
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_noRoom last htw R hest hprobes0 hhandoff hprobe_seen hprobe_ans hece
    hlast_send hchal_win hchal_cnt huna_max hu hnxt hx_ne hnc htx_syn htx_data

end TwNoRoom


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

/-- `RowSackCong` holds automatically for `CLOSING -> TIME-WAIT` once our FIN is acknowledged
(`c'.send.una = c'.send.max` forces `c'.sacked.len.val = 0` via `RunsInv`). -/
theorem rowSackCong_closing_to_timeWait
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {c' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hsacked : TcpLayerSackInv.RunsInv lwE c'.sacked c'.send.una.val c'.send.max.val)
    (huna_max : c'.send.una = c'.send.max) :
    RowSackCong lwE c' inc' := by
  rw [huna_max] at hsacked
  exact RowSackCong.of_empty (runs_len_zero_of_eq hsacked)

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
    (hreact : ∀ e ∈ es, Reaction e) :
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
      karn_before := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2 _ => by
        rw [huna_max'] at hy1; rw [hsmax] at hy2; omega
      karn_after := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hy1 hy2 _ => by
        rw [huna_max'] at hy1; rw [hsmax] at hy2; omega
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
    (huna_max : c'.send.una = c'.send.max) :
    RowReads c' inc' := by
  have h4t : HasFourTuple row.state := by rw [hcl]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hcl]; exact conn.State.noConfusion
  have hprobes0 : c'.probes_unanswered = 0#u8 := by
    rcases hprobes_on_or_off with hz | ⟨hka_far, hsame⟩
    · exact hz
    · rw [hsame]; exact old.ka_off_probes h4t hka_far
  have notSynRecv : c'.state ≠ .SynReceived := by rw [htw]; exact conn.State.noConfusion
  obtain ⟨wnd, marker⟩ := unsent_of_not (Or.inl notSynRecv)
  refine
    { ka_off_probes := kaOffProbes_of_zero hprobes0
      tw_probes_zero := twProbesZero_of_zero hprobes0
      ecn_off_quiet := fun _ hoff => by
        rw [hagreed_ecn] at hoff
        rw [hece_off hoff]
        exact old.ecn_off_quiet h4t hoff
      ecn_may_mark := fun _ _ _ hon => by
        rw [hagreed_ecn] at hon
        exact hmay (old.ecn_may_mark h4t hnss
          (ecnMayMarkReady_of_not_synRecv (by rw [hcl]; exact conn.State.noConfusion)) hon)
      tw_no_handoff := twNoHandoff_of_none hhandoff
      challenge_sync := by
        rcases hchal with hsame | hexact
        · intro _
          have hbase := challengeSync_of_append (row := row)
            (row' := { c' with incarnation.state := row.state })
            (es := .received x m :: es)
            old.challenge_sync rfl hnow_le hsame h4t
          rw [hag, hlog]
          exact hbase
        · intro _; exact hexact
      syn_sent := synSent_of_not_synSent (by rw [htw]; exact conn.State.noConfusion)
      probe_sync := fun _ => by
        obtain ⟨hiff, hans0⟩ := old.probe_sync h4t
        refine ⟨?_, ?_⟩
        · show (c'.retrans.probe_seen = true ↔ effProbeAny inc'.agreed inc'.proto = true)
          rw [hprobe_seen, heff_probes]
          exact hiff
        · rcases hprobe_ans with hans_eq | hans_imp
          · rw [hans_eq, hprobe_seen]; exact hans0
          · exact hans_imp
      crossing_taken := crossingTaken_of_not_synRecv notSynRecv
      crossing_awaited := crossingAwaited_of_not_synRecv notSynRecv
      unsent_wnd := wnd
      unsent_crossing := marker
      awaited_syns := awaitedSyns_of_not_synRecv notSynRecv
      reopened_settled := reopenedSettled_of_not_synRecv notSynRecv
      fin_ack_owed := finAckOwed_of_tw htw
      awaited_fresh := awaitedFresh_of_not_synRecv notSynRecv
      synrecv_max := synRecvMaxLe_of_not_synRecv notSynRecv
      awaited_open := awaitedOpen_of_not_synRecv notSynRecv
      awaited_quiet := awaitedQuiet_of_not_synRecv notSynRecv
      syn_unseen := synUnseen_of_tw htw
      synack_head := synackHead_of_tw htw
      shift_off := hshift old.shift_off
      closing_no_text := closingNoText_of_not_closing (by rw [htw]; exact conn.State.noConfusion)
      synack_ack := synAckAck_of_tw htw
      seat_reads := seatReads_of_tw htw
      syn_recv_fresh := synRecvFresh_of_not_synRecv notSynRecv
      rto_armed := rtoArmed_of_una_eq_max huna_max }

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
    (hreact : ∀ e ∈ es, Reaction e) :
    RowRecords lwE c' inc' :=
  ⟨rowRecovery_closing_to_timeWait old.1 hcl htw hiss hsmax huna_max' hadv hflight
      hu hu' hnxt' hbefore_out hrecover hloss hhandoff hrtoEst hlast_send hag hlog hreact,
   rowReads_closing_to_timeWait old.2.1 hcl htw hprobes_on_or_off hagreed_ecn hshift hece_off
      hmay hhandoff hnow_le hchal hprobe_seen hprobe_ans heff_probes hag hlog
      (huna_max'.trans hsmax.symm),
   rowPathCong_closing_to_timeWait htw,
   rowSackCong_closing_to_timeWait hsacked (huna_max'.trans hsmax.symm)⟩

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
#print axioms TcpLayerTopRowsInvPlusClose.arrive_time_wait_due_full_queue_records
#print axioms TcpLayerTopRowsInvPlusClose.arrive_time_wait_due_full_queue_plus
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
