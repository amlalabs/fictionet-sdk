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
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Calm.Tail.SlotInvTickTail
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Ecn.Slot
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.TickEcnDeferredNotDueStep
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Shared.HostReadsSnocTimerEntry
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoOk (TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus
  recordsInv_step)
open TcpLayerTopRowsInvPlusSteps (SendColdKept rowRecords_of_append_finAckOwed)
open TcpLayerTopRecoverable (extendLast csSnoc)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickHeldFuture

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section HeldFutureCore

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **A `heldFuture` ECN timer-hold release keeps `TcpTopRel` and `RecordsInv` with `es = []`.**
Slot `at_` holds `row` satisfying `TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now`
and records the pacing expiry on the selected incarnation.
The arrival tick runs `Conn::tick` at the host clock `now` and writes `row1` back with flags
raised. Because the deferred deadline is not yet due, `es = []` (`cs' = cs`), preserving
`TcpTopRel`, `RowsInv`, `NotBeforeInv`, `DueInv`, and `RecordsInv`. -/
theorem tick_row_held_future_rel_with_last {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (notTimeWait : row.state ≠ .TimeWait) (guard : TcpLayerTopRowReads.IssGuard row)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1) :
    let after := raiseFlags row1 { s with rows := back (some row1) }
    let nm := slotRecordId at_ row
    let es := [closeEv nm (endsToPair row.ends) (.ecnHoldReleased now.val)]
    TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
    (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧
    (∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ es) ∧ DueInv deviceMtu mem laws after cs' (l ++ es) ∧
      (∀ n, n ≠ nm → cs' n = cs n) ∧
      (RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws after cs')) ∧
    row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = row.state := by
  set bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  set bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  set eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  set eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hnow_le : row.now.val ≤ now.val := by
    rw [← hnow]
    exact hRel.clock_inv.row_now_le at_ row hslot
  have hle : row.now.val ≤ row0.now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · exact hnow_le
    · exact Nat.le_refl _
  have hclk : row0.now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    split
    · rw [hnow]
    · exact hRel.clock_inv.row_now_le at_ row hslot
  have hle0 : row0.now.val ≤ now.val := by rw [← hnow]; exact hclk
  have hnc : now.val ≤ s.clock.val := by rw [hnow]
  have hold0 := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hslot0 : SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row0 :=
    slotInv_now_bump hold0 hle hclk
  obtain ⟨hft, rowI, r2, deadline, a', at', pt', wt', hk, hdeadline, hr2,
    hack_s, hpers, hwt, hrow1⟩ :=
    tick_ecn_deferred_not_due_step bR bM eR eM hslot0 hnow.symm
      (held.1.with_now row0.now) held.2 notDue hrun
  have keptIdleFields := idleKept_fields hk
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { rowI with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline }
  have hr2eq : r2 = { rowI with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask } := ok_inj (hr2.symm.trans hm)
  have hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) = (rowI.cold_mask.val &&& conn.COLD_LIMITED.val) :=
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ mask hm; h
  have hmaskIw : (mask.val &&& conn.COLD_IW.val) = (rowI.cold_mask.val &&& conn.COLD_IW.val) :=
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bR bM eR eM _ mask hm; h
  have k1 : r2.state = row.state := by rw [hr2eq]; exact keptIdleFields.state
  have k2 : r2.generation = row.generation := by rw [hr2eq]; exact keptIdleFields.generation
  have k3 : r2.ends = row.ends := by rw [hr2eq]; exact keptIdleFields.ends
  have k4 : r2.bound = row.bound := by rw [hr2eq]; exact keptIdleFields.bound
  have k5 : r2.reset = row.reset := by rw [hr2eq]; exact keptIdleFields.reset
  have k6 : r2.reports = row.reports := by rw [hr2eq]; exact keptIdleFields.reports
  have k9 : r2.owes = true := by rw [hr2eq]; exact keptIdleFields.owes
  have kbit : (r2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hr2eq]
    exact hbit.trans (show (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) = _ by rw [keptIdleFields.cold_mask])
  have g1 : row1.state = row.state := by rw [hrow1]; exact k1
  have g2 : row1.generation = row.generation := by rw [hrow1]; exact k2
  have g3 : row1.ends = row.ends := by rw [hrow1]; exact k3
  have g4 : row1.bound = row.bound := by rw [hrow1]; exact k4
  have g5 : row1.reset = row.reset := by rw [hrow1]; exact k5
  have g6 : row1.reports = row.reports := by rw [hrow1]; exact k6
  have gbit : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by rw [hrow1]; exact kbit
  have hftI : HasFourTuple rowI.state := by rw [keptIdleFields.state]; exact hft
  have hid : slotRecordId at_ rowI = slotRecordId at_ row := by unfold slotRecordId; rw [keptIdleFields.generation]
  have hid1 : slotRecordId at_ row1 = slotRecordId at_ row := by unfold slotRecordId; rw [g2]
  have hdeadI : deadline.val =
      min (rowI.retrans.retry_since.val + rowI.rtt.rto.val) seq.FAR.val := by
    rw [keptIdleFields.retrans, keptIdleFields.rtt]; exact hdeadline
  set nm := slotRecordId at_ row
  set p := endsToPair row.ends
  set release : Entry Msg := .ecnHoldReleased now.val
  set tag : Tagged Msg := ⟨some p, none, .entry release⟩
  set e0 : CallsEv Msg := closeEv nm p release
  set after := raiseFlags row1 { s with rows := back (some row1) }
  have stepLogged : OnlyLogged (toHostLog [e0]) :=
    OnlyLogged.entry rfl
  have timeList : ∀ e ∈ [e0], e.time = some s.clock.val := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    rw [hnow]
    rfl
  have atClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val [e0] :=
    TcpLayerTopTimersTickShared.at_of_time_list _ timeList
  have own : ∀ e ∈ [e0], (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, rfl⟩
  let recordStep (cs' : Nat → List (Inc Msg)) : Prop :=
    (TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ [e0]) h →
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [e0])) cs' (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ [e0]) →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [e0] now.val now.val) ∧
    ∃ pre inc, cs nm = pre ++ [inc] ∧ cs' nm = pre ++ [extendLast inc (.entry release)]
  have hframed :=
    TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (quiet := fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)
      (receiveQuiet := fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)
      (s := s) (s' := raiseFlags row1 { s with rows := back (some row1) })
      (l := l) (h := h) (at_ := at_) (row := row) (row' := row1)
      (es := [e0]) (xs := [tag]) (cs := cs) (recordsFit := recordStep)
      (stillReopen := fun _ => by rw [hrow1, hr2eq]; exact keptIdleFields.reopen)
      (ordinary := by
        intro n x u member impossible
        have hm : HostEv.conn n x ∈ [HostEv.conn nm tag] := member
        obtain same := List.mem_singleton.mp hm
        obtain rfl := (HostEv.conn.inj same).2
        dsimp only [tag, release] at impossible
        cases impossible)
      (hdtw := fun _ _ _ _ le => ⟨fun _ => by
        have time := hRel.clock_inv.clock_lt_far
        have notDue : ¬ (_ ≤ _ ∧ _ < _) := notDue
        rw [hnow] at le time
        rw [hrow1, hr2eq]
        change _ < deadline.val
        rw [hdeadline]
        change _ < min (row.retrans.retry_since.val + row.rtt.rto.val) _
        omega, .of_ne (by rw [g1]; exact notTimeWait)⟩)
      hRel hslot hup raiseFlags_ro raiseFlags_ao g2 g3 g4 (Or.inl g5)
      (ne_closed_of_ft hft) (Or.inl g1)
      (fun _ hb => ⟨ne_closed_of_ft hft, by rw [← gbit]; exact hb⟩)
      rfl stepLogged
      (by intro x hx; obtain rfl := List.mem_singleton.mp hx; rfl)
      (by intro x hx; obtain rfl := List.mem_singleton.mp hx; rw [hnow]; rfl)
      (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept (by intro e he; obtain rfl := List.mem_singleton.mp he; exact ⟨rfl, rfl, rfl, rfl⟩))
      timeList
      (by intro _ st e he; obtain rfl := List.mem_singleton.mp he; rfl)
      (fun prs hprs hnd hmem => by
        refine ⟨prs, ?_, hnd, ?_⟩
        · unfold pendingReports at hprs ⊢
          rw [pendingReportsFrom_append, hprs, Option.bind_some]
          rfl
        · intro n r
          have hrp : rowPendingReports row1 = rowPendingReports row := by
            unfold rowPendingReports; rw [g6]
          rw [hrp]
          constructor
          · intro hin
            by_cases hn : n = nm
            · subst hn; exact Or.inr ⟨rfl, (hmem r).1 hin⟩
            · exact Or.inl ⟨hin, hn⟩
          · rintro (⟨hin, _⟩ | ⟨rfl, hr⟩)
            · exact hin
            · exact (hmem r).2 hr)
      (by
        obtain ⟨_, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
        have hrp : rowPendingReports row1 = rowPendingReports row := by
          unfold rowPendingReports; rw [g6]
        rw [g6, hrp]
        exact hp2 at_ row hslot)
      hR hRows oldNotBefore oldDue
      (fun hold => by
        have h1 := slotInv_now_bump (slotInv_now_bump hold hle hclk) hle0 hnc
        have hB := slotInv_idle_kept (deviceMtu := deviceMtu) (slotInv_owes_true h1 hft) hft rfl rfl hk
        have hfr := hold.slot_wf.connected
        obtain ⟨_, issLE, unaLE, nextLE, _, flight, _, maxWindow, _, _, _, _, _, _, _, _, _, _,
          _, _, lastClock, _, _, _, _, _, _, _, _, inc, last, hrm0, _⟩ := hfr hft
        obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.mp last
        have hmI : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm rowI inc :=
          rmi_idle_kept
            (TcpLayerTopTimersTickRfc.rmi_owes_true
              (TcpLayerTopTimersTickRfc.rmi_now_bump (TcpLayerTopTimersTickRfc.rmi_now_bump hrm0 hle) hle0))
            rfl (fun _ => Nat.le_trans lastClock (Nat.le_trans hle hle0))
            (fun off => (hold.idle_deadlines_exact.2.2.1 off).1)
            (fun on => (hold.idle_deadlines_exact.2.2.2.1 on).1) hk
        have hunaI : rowI.send.una = rowI.send.max := by
          rw [keptIdleFields.send]
          exact UScalar.eq_of_val_eq (Nat.le_antisymm (le_trans unaLE nextLE)
            (Nat.le_of_not_gt held.1.no_outstanding))
        have bounds (_ : HasFourTuple rowI.state) : RowBounds rowI := by
          unfold RowBounds
          rw [keptIdleFields.send]
          exact ⟨issLE, le_trans unaLE nextLE, (span_of_room flight)⟩
        have hntwI : rowI.state ≠ .TimeWait := by rw [keptIdleFields.state]; exact notTimeWait
        have hnm : nm ∈ names (toHostLog l) := hmI.in_names
        have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
        have clockInv := hRel.clock_inv
        have oldRecord := hR.1 nm hnm
        have hok : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) :=
          oldRecord.2.2.2.2.2.2.2.2 inc hinc_mem
        have timeOrder : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val := by
          rw [← hnow]
          exact TcpLayerTopTimersTickShared.ev_time_le_of_recReads oldRecord
            (fun ev mem ta time => clockInv.host_time_le _ (TcpLayerTopRecoverable.mem_subLog mem) ta time)
            inc hinc_mem
        have hretI : rowI.timers.retransmit.val ≤ now.val ∧
            rowI.timers.retransmit.val < seq.FAR.val := by
          rw [keptIdleFields.timers_retransmit]
          exact held.1.retransmit_due
        obtain ⟨hok', hno'⟩ := TcpLayerTopTimersTickEcnRfc.ecn_hold_released_ok
          hok hmI.no_pending_obl timeOrder
          (TcpLayerTopTimersTickEcnRfc.ecn_pacing_deadline hmI hftI hntwI hretI)
        have hpair : inc.pair = p := (hmI.pair_eq hftI).symm.trans (by rw [keptIdleFields.ends])
        set inc' := extendLast inc (.entry release)
        set newCs := csSnoc cs nm pre inc (.entry release)
        have rowClock : rowI.now.val = now.val := congrArg UScalar.val keptIdleFields.now
        have hlog : entries inc'.log = entries inc.log ++ [release] :=
          TcpLayerTopTimersTickEcnRfc.entries_extendLast inc release
        have hpr : inc'.proto = inc.proto := by
          change proj (entries inc'.log) = proj (entries inc.log)
          rw [hlog]
          simp [release, proj, List.filterMap_append, Entry.event?]
        have newLast : newCs nm = pre ++ [inc'] := by simp [newCs, csSnoc, inc']
        have keepOther : ∀ n, n ≠ nm → newCs n = cs n :=
          fun n ne => by unfold newCs csSnoc; exact ite_eq_right ne
        have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (toHostLog (l ++ [e0])) newCs (tcpCookieTags cookieKey) := by
          rw [toHostLog_append]
          exact TcpLayerTopTimersTickShared.hostReads_snoc_timer_entry hR hnm hcs (t := now.val) (some p)
            release
            (fun ev mem ta time => by rw [← hnow]; exact clockInv.host_time_le ev mem ta time)
            (fun q eq => by cases eq; exact hpair.symm) rfl rfl rfl rfl rfl
            (fun ev eq => by dsimp only [release] at eq; cases eq) (fun _ eq => by dsimp only [release] at eq; cases eq)
            ⟨(fun _ _ eq => by dsimp only [release] at eq; cases eq), (fun _ _ eq => by dsimp only [release] at eq; cases eq), (fun _ _ eq => by dsimp only [release] at eq; cases eq)⟩
            (fun hend => by change ended inc'.proto = true at hend; rw [hpr, hmI.not_ended] at hend; cases hend)
            hRows.handOffs_complete
            (fun _ eq => by dsimp only [release] at eq; cases eq)
            (TcpLayerTopRecoverable.incOk_snoc_no_receive hR hnm hcs tag
              (by intro rx more; simp [tag, release, entries]) hRows.handOffs_complete hok')
        obtain ⟨net, _, _, trace⟩ := hok
        have hclean := cong_clean_of_row hmI (bounds hftI).1 hunaI
          (by rw [keptIdleFields.send]; exact maxWindow) trace
        have hrm2 : ∀ mask' : U8,
            r2 = { rowI with
              incarnation.ecn.timer_hold := false
              incarnation.timers.retransmit := deadline
              incarnation.cold_mask := mask' } →
            ∀ w : U64, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [e0]) nm
              { r2 with incarnation.timers := { r2.timers with wake := w } } inc' := by
          intro mask' heq w
          have kept := rmi_ecn_hold_released (mask := mask') (deadline := deadline) (now := now.val)
            hmI bounds hftI hunaI hntwI (fun est => (hclean hftI est).2) (by rw [← hlog]; exact hno')
          rw [hpair] at kept
          rw [heq]
          exact rmi_wake_set w kept
        obtain ⟨w, _, hw⟩ := TcpEffect.settle_exists r2.timers
        have past : row.send.una ≠ row.send.iss := fun start => nomatch held.1.timer_held.symm.trans
          (guard ((hRows.syn_una_iss_sync at_ row hslot hft).2 start) start).1
        have hC := (TcpLayerTopTimersTickEcnSlot.slotInv_ecn_release (es := [e0]) (cs' := newCs)
          (inc := inc) (inc' := inc') bR bM eR eM hB hftI hunaI
          (by rw [keptIdleFields.send]; exact past) keptIdleFields.owes (Or.inr hdeadI) hr2 hw
          (by rw [hid]; exact hcs) (by rw [hid]; exact newLast) rfl hpr hlog trivial
          rowClock.le (hretI.1.trans rowClock.ge) (by exact_flag hno')
          (fun mask' heq => by rw [hid]; exact hrm2 mask' heq w)).1
        have hT := slotInv_tick_tail hC (show HasFourTuple r2.state by rw [k1]; exact hft) k9
          (tick_ack_cases hack_s) hpers hwt
        have hT1 : SlotInv laws config key cookieKey deviceMtu newCs (l ++ [e0]) s.clock s.reports_owed s.advice_owed at_ row1 := by
          rw [hrow1]
          exact hT
        refine ⟨newCs, inc', hR', keepOther, ?_, hRows.reopen_no_syn_data nm hnm inc hinc_mem,
          ?_, ?_, slotInv_host hT1 hup.clock raiseFlags_ro raiseFlags_ao,
          (fun hc => absurd (g1.symm.trans hc) (ne_closed_of_ft hft)), ?_, ?_⟩
        · exact ⟨pre, inc, hcs, newLast, rfl, rfl, rfl, rfl⟩
        · intro listening
          have ended' := ended_of_nextStart_listen inc'.toConn listening
          change ended inc'.proto = true at ended'
          rw [hpr, hmI.not_ended] at ended'
          cases ended'
        · rw [hpr]
          exact hRows.all_syns_ws nm hnm inc hinc_mem
        · intro _
          rw [hrow1]
          exact rmi_tick_tail_of (row := { r2 with incarnation.timers := { r2.timers with wake := w } })
            (hrm2 r2.cold_mask (by rw [hr2eq]) w) (tick_ack_cases hack_s)
        · refine ⟨fun post postReads postRows => ?_, pre, inc, hcs, newLast⟩
          have changed :
              TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s after cs newCs l [e0]
                s.clock.val at_ row row1 pre inc inc' := by
            refine
              { slot := hslot
                at_row := hup.at_row
                count := hup.count
                other := hup.other
                generation_eq := g2
                cs_nm := hcs
                cs'_nm := newLast
                cs'_other := keepOther
                start_eq := rfl
                pair_eq := rfl
                carried_eq := rfl
                agreed_eq := rfl
                match0 := hrm0
                quiet := ?_
                clk_le := by rw [hup.clock]
                reports_owed := raiseFlags_ro }
            intro tagged found
            change tagged ∈ [HostEv.conn nm tag] at found
            obtain rfl := List.mem_singleton.mp found
            exact ⟨tag, rfl, rfl, by rw [hnow]; rfl⟩
          have timed := TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step
            (reduced := false) hRel hR hRows post postReads postRows changed hup.clock
            (ne_closed_of_ft hft) g1 hpr atClock own
            (by intro event member t feedback; obtain rfl := List.mem_singleton.mp member; nofun)
          simpa only [hnow] using timed.2.2)
  obtain ⟨rel', cs', reads', rows', nb', due', other, timed, pre, inc, oldLast, newLast⟩ := hframed
  have hk_row : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now := hk
  have hrowClock : row.now.val ≤ row1.now.val := by
    rw [hrow1, hr2eq]
    change row.now.val ≤ rowI.now.val
    rw [keptIdleFields.now]
    exact hnow_le
  have hrec_step : RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws after cs' := by
    intro holdRec
    refine recordsInv_step holdRec hup.count hup.other other hslot hup.at_row (fun lastRec => ?_)
      (fun _ => .of_four (by rw [g1]; exact hft))
    rw [oldLast] at lastRec
    rw [hid1, newLast]
    have retryLe (old : RowRecords deviceMtu (runsLaw laws) row inc) :
        row.retrans.retry_since.val ≤ now.val := by
      have connected := (hRows.slot_wf at_ row hslot).connected hft
      obtain ⟨_, _, matched, -⟩ := connected.matched
      have idle : row.send.una = row.send.max := UScalar.eq_of_val_eq (Nat.le_antisymm
        (connected.una_le_next.trans connected.next_le_max) (Nat.le_of_not_gt held.1.no_outstanding))
      obtain ⟨o, origin, _, since, -⟩ := (old.1.handoff_sync hft idle).1 held.2
      rw [← since]
      exact TcpLayerTopTimersRtoRfc.deferred_origin_time_le
        (TcpLayerTopRecoverable.entries_time_le_of_hostReads hR
          (by rw [← hnow]; exact hRel.clock_inv.host_time_le) matched.in_names inc
          (by rw [oldLast]; exact List.mem_append_right _ List.mem_cons_self)) o origin
    exact lastRec.of_snoc
      (expiry := fun _ => .of_not_silent (fun silent => by
        have added := TcpLayerTopTimersTickEcnRfc.entries_extendLast inc release
        have prior := silent.of_extension added rfl (TcpLayerSynExpiry.activeOpen_frame added rfl)
        have last : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [oldLast]; simp
        obtain ⟨other, lastOther, matched, _⟩ := ((hRows.slot_wf at_ row hslot).connected hft).matched
        obtain rfl : inc = other := Option.some.inj (last.symm.trans lastOther)
        obtain ⟨_, _, _, trace⟩ := (hR.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? last)
        have state := TcpLayerTopRowsInvPlus.synSent_of_silent hft trace.1 matched.phase_eq prior
        exact Bool.noConfusion (((lastRec.snoc_last).2.1.syn_sent state).hold_clear.symm.trans held.1.timer_held)))
      (fun old => rowRecords_of_held_future (hheld := held.1.timer_held) old hnow_le held.1.no_outstanding hk_row hr2eq
        (tick_ack_cases hack_s) hrow1
        held.2 (fun hfar => by
          have hlt := held.1.retransmit_due.2
          rw [hfar] at hlt
          exact Nat.lt_irrefl _ hlt) hdeadline (retryLe old) hmaskLim hmaskIw)
      (by
        intro old released waiting
        obtain ⟨_, _, _, _, _, _, idle⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk_row
        have owner : row1.orphaned = row.orphaned := by rw [hrow1, hr2eq, idle]
        exact TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.append_quiet
          (event := release) (rest := []) (old (owner ▸ released) (g1 ▸ waiting))
          (TcpLayerTopTimersTickEcnRfc.entries_extendLast inc release) rfl rfl rfl
          (by rw [hrow1, hr2eq, idle]) (by rw [hrow1, hr2eq, idle]))
      (fun retry => retry.of_send_silent (by rw [hrow1, hr2eq]; exact keptIdleFields.flight)
        (by rw [hrow1, hr2eq]; exact keptIdleFields.send)
        (by rw [hrow1, hr2eq]; exact keptIdleFields.agreed)
        (by rw [hrow1, hr2eq]; exact keptIdleFields.state) rfl
        (TcpLayerTopTimersTickEcnRfc.entries_extendLast inc release)
        (fun e member => by obtain rfl := List.mem_singleton.mp member; rfl))
  exact ⟨rel', by simpa only [hnow] using atClock,
    timerMade_of_closeEvs (nm := nm) (p := p) (E := [release]) own, timed rel' reads' rows',
    ⟨cs', reads', rows', nb', due', other, hrec_step⟩, g2, g3, g1⟩

/-- The `heldFuture` arrival tick step with exact slot write-back, frame, and `RecordsInv`. -/
theorem tick_row_out_held_future_with_last {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (notTimeWait : row.state ≠ .TimeWait) (guard : TcpLayerTopRowReads.IssGuard row)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    let nm := slotRecordId at_ row
    let es := [closeEv nm (endsToPair row.ends) (.ecnHoldReleased now.val)]
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
    TickFrame mem s s' at_ ∧
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
    (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧
    (∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ nm → cs' n = cs n) ∧
      (RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws s' cs')) ∧
    row1.generation = row.generation ∧ row1.state = row.state ∧ SlotSome mem s' at_ row1 := by
  obtain ⟨kept, atNow, own, timed, records, gen, _, state⟩ :=
    tick_row_held_future_rel_with_last rel hR hRows oldNotBefore oldDue clock slot read
      held notDue notTimeWait guard run
  have step : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simpa [TickRun, held.1.wake_due] using run
  have result := tick_row_out_of_due slot read (Or.inl held.1.wake_due) step (Or.inl state)
    ⟨_, kept, atNow, own_of_timerMade own⟩ tick
  rw [tick_row_for_take_spec mem s at_ now row row1 back read step] at tick
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj tick)
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) read
  exact ⟨result, tickFrame_of_slotUpdate hup rfl rfl, kept, atNow, own, timed, records,
    gen, state, (slot_cases hup slot at_ row1).2 (Or.inl ⟨rfl, rfl⟩)⟩

end HeldFutureCore

#print axioms tick_row_held_future_rel_with_last
#print axioms tick_row_out_held_future_with_last

end TcpLayerTopTimersTickHeldFuture
