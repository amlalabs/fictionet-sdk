import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Bridges.UnaEqNxtCongClean
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Calm.Tail.SlotInvTickTail
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Ecn.Slot
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # Phase 4 (`TcpLayerTopTimersTickEcnRel`): an ECN timer-hold release keeps `TcpTopRel`

`tick_row_ecn_release_rel_with_last`: the arrival tick moves the row clock to `now` (the host
clock) and `Conn::tick` releases an ECN timer hold (`TickEcnRelease`: the
retransmission timer reached with nothing outstanding and `ecn.timer_hold = true`):
`timers.retransmit := FAR`, `timer_hold := false`, `refresh_cold_mask`, then the tail
(delayed ACK, persist stop, wake settle). The row is written back and the flags raised
(`tick_row_for_take_spec`'s non-LISTEN result).

Outside TIME-WAIT the release logs `.timerExpired now` for the row's record (the
expiry that answers the reactions to ECE the hold stood for) and `TcpTopRel` holds of
the grown log (Frame B, `rel_of_slot_update_log`). In TIME-WAIT the hold is tied to
nothing in the log and the release logs nothing (Frame A, `rel_of_slot_update`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickRelOut
open TcpLayerTopRecoverable (extendLast csSnoc)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickEcnRel

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}


section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **An ECN timer-hold release keeps `TcpTopRel`.** Slot `at_` holds `row`; the
arrival tick runs `Conn::tick` at the host clock `now` in the branch
`TickEcnRelease`. The host after the write-back and the raised flags meets
`TcpTopRel` with the log grown by own events `es` at `now`: `[.timerExpired now]` of
the row's record outside TIME-WAIT, nothing in TIME-WAIT. The row keeps its
generation, four-tuple and state. -/
theorem tick_row_ecn_release_rel_with_last {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hbr : TickEcnRelease row now)
    (noHandoff : row.retrans.first_handoff = .None)
    (noRetry : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      earliestRtoPosition inc.agreed (entries inc.log) = none)
    (hguard : TcpLayerTopRowReads.IssGuard row) (hfinPast : TcpLayerTopRowReads.FinPastIss row)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1) :
    let after := raiseFlags row1 { s with rows := back (some row1) }
    (∃ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧
      TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws after cs' (l ++ es) ∧ DueInv deviceMtu mem laws after cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (∃ pre inc, cs (slotRecordId at_ row) = pre ++ [inc] ∧
          ((row.state = .TimeWait ∧ cs' (slotRecordId at_ row) = pre ++ [inc]) ∨
          (row.state ≠ .TimeWait ∧ cs' (slotRecordId at_ row) =
            pre ++ [extendLast inc (.entry (.timerExpired now.val))])))) ∧
    row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = row.state := by
  set bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  set bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  set eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  set eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    with hrow0
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hle : row.now.val ≤ row0.now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · rename_i hg; have : row.now.val < now.val := hg; omega
    · exact le_refl _
  have hclk : row0.now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    have := hRel.clock_inv.row_now_le at_ row hslot
    split
    · rw [hnow]
    · exact this
  have hle0 : row0.now.val ≤ now.val := by rw [← hnow]; exact hclk
  have hnc : now.val ≤ s.clock.val := by rw [hnow]
  have hold0 := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨hft, rowI, r2, a', at', pt', wt', hk, hr2, hack_s, hpers, hwt, hrow1⟩ :=
    tick_ecn_shape bR bM eR eM (slotInv_now_bump hold0 hle hclk) hnow.symm
      (hbr.with_now row0.now) noHandoff hrun
  have keptIdleFields := idleKept_fields hk
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { rowI with
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
  have hr2eq : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI } := ok_inj (hr2.symm.trans hm)
  -- the fields of the released row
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
  refine ⟨?_, g2, g3, g1⟩
  -- the row facts of a reading
  have hrow_of : ∀ (cs : Nat → List (Inc Msg)),
      SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ rowI ∧
      ∃ pre inc, cs (slotRecordId at_ row) = pre ++ [inc] ∧
        RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) rowI inc ∧
        RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc ∧
        rowI.send.iss.val ≤ rowI.send.una.val ∧ rowI.send.una = rowI.send.max ∧
        rowI.send.max_window.val ≤ 1073725440 := by
    intro cs hold
    have h1 := slotInv_now_bump (slotInv_now_bump hold hle hclk) hle0 hnc
    have hB := slotInv_idle_kept (deviceMtu := deviceMtu) (slotInv_owes_true h1 hft) hft rfl rfl hk
    have hfr := hold.slot_wf.connected
    obtain ⟨_, a2, a3, a4, _, _, _, a8, _, _, _, _, _, _, _, _, _, _, _, _, a21, _, _, _, _, _, _,
      _, _, inc, hlast, hm, _⟩ := hfr hft
    obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.mp hlast
    have hmI : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) rowI inc :=
      rmi_idle_kept
        (TcpLayerTopTimersTickRfc.rmi_owes_true
          (TcpLayerTopTimersTickRfc.rmi_now_bump (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle) hle0))
        rfl (fun _ => Nat.le_trans a21 (Nat.le_trans hle hle0))
        (fun off => (hold.idle_deadlines_exact.2.2.1 off).1)
        (fun on => (hold.idle_deadlines_exact.2.2.2.1 on).1) hk
    have huv : row.send.una.val = row.send.max.val := by
      have := hbr.no_outstanding; omega
    refine ⟨hB, pre, inc, hcs, hmI, hm, by rw [keptIdleFields.send]; exact a2, ?_, by rw [keptIdleFields.send]; exact a8⟩
    rw [keptIdleFields.send]; exact UScalar.eq_of_val_eq huv
  by_cases htw : row.state = .TimeWait
  · obtain ⟨_, _, _, _, _, matched, _⟩ := hrow_of cs hold0
    have stopped := matched.tw_retransmit_clear htw
    exact False.elim ((Nat.ne_of_lt hbr.retransmit_due.2) (congrArg UScalar.val stopped))
  · -- outside TIME-WAIT: the expiry is logged (Frame B)
    set nm := slotRecordId at_ row with hnm_def
    set p := endsToPair row.ends with hp_def
    set x0 : Tagged Msg := ⟨some p, none, .entry (.timerExpired now.val)⟩ with hx0
    set e0 : CallsEv Msg := .host (.conn nm x0) with he0
    have stepLogged : OnlyLogged (toHostLog [e0]) := by
      rw [he0, hx0]
      exact OnlyLogged.entry rfl
    have he0_time : ∀ e ∈ [e0], e.time = some s.clock.val := by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      rw [hnow]
      rfl
    have atClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val [e0] :=
      TcpLayerTopTimersTickShared.at_of_time_list _ he0_time
    have own : ∀ e ∈ [e0], (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e := by
      intro e found
      obtain rfl := List.mem_singleton.1 found
      exact ⟨rfl, rfl⟩
    refine ⟨[e0], by simpa only [hnow] using atClock,
      timerMade_of_closeEvs (nm := nm) (p := p) (E := [.timerExpired now.val]) own, ?_⟩
    have hntwI : rowI.state ≠ .TimeWait := by rw [keptIdleFields.state]; exact htw
    let installed : Tcp M Bf Rn Rw Ow := raiseFlags row1 { s with rows := back (some row1) }
    let timing (records : Nat → List (Inc Msg)) : Prop :=
      (TcpTopRel mem laws config key cookieKey deviceMtu installed (l ++ [e0]) h →
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [e0])) records (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu installed records (l ++ [e0]) →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [e0] now.val now.val) ∧
      ∃ pre inc, cs nm = pre ++ [inc] ∧
        records nm = pre ++ [extendLast inc (.entry (.timerExpired now.val))]
    refine (fun framed => by
        obtain ⟨chosen, postReads, postRows, postNotBefore, postDue, otherRecords, timed, pre0,
          inc0, lastOld, lastNew⟩ := framed.2
        exact ⟨timed framed.1 postReads postRows, framed.1,
          chosen, postReads, postRows, postNotBefore, postDue, otherRecords,
          pre0, inc0, lastOld, Or.inr ⟨htw, lastNew⟩⟩)
      (TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (row := row) (row' := row1)
      (es := [e0]) (xs := [x0]) (recordsFit := timing)
      (timer := ⟨rfl, fun _ => hft⟩)
      (stillReopen := fun _ => by rw [hrow1, hr2eq]; exact keptIdleFields.reopen)
      (ordinary := by
        intro n tag u member impossible
        change HostEv.conn n tag ∈ [HostEv.conn nm x0] at member
        obtain same := List.mem_singleton.mp member
        obtain rfl := (HostEv.conn.inj same).2
        cases impossible)
      (hdtw := fun _ _ _ _ le => ⟨fun _ => by
        rw [hrow1, hr2eq]; exact le.trans_lt hRel.clock_inv.clock_lt_far, .of_ne (by rw [g1]; exact htw)⟩)
      hRel hslot hup
      raiseFlags_ro raiseFlags_ao g2 g3 g4 (Or.inl g5) (ne_closed_of_ft hft) (Or.inl g1)
      (fun _ hb => ⟨ne_closed_of_ft hft, by rw [← gbit]; exact hb⟩)
      rfl stepLogged
      (by intro x hx; rw [List.mem_singleton] at hx; subst hx; rfl)
      (by intro x hx; rw [List.mem_singleton] at hx; subst hx; rw [hnow]; rfl)
      (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept (by intro e he; rw [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl⟩))
      he0_time
      (by intro _ st e he; rw [List.mem_singleton] at he; subst he; rfl)
      ?_ ?_ hR hRows oldNotBefore oldDue ?_)
    · -- the queued reports are unchanged
      intro prs hprs hnd hmem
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
          · exact (hmem r).2 hr
    · -- the pending flag
      obtain ⟨_, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
      have hrp : rowPendingReports row1 = rowPendingReports row := by
        unfold rowPendingReports; rw [g6]
      rw [g6, hrp]
      exact hp2 at_ row hslot
    · -- the new reading of the record
      intro hold
      obtain ⟨hB, pre, inc, hcs, hmI, hm, hissI, hunaI, hmwI⟩ := hrow_of cs hold
      have hci := hRel.clock_inv
      have hnm : nm ∈ names (toHostLog l) := hmI.in_names
      have hrec := hR.1 nm hnm
      have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
      have hok := hrec.incOk inc hinc_mem
      have hevt : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ now.val := by
        rw [← hnow]
        exact TcpLayerTopTimersTickShared.ev_time_le_of_recReads hrec
          (fun x hx ta hta => hci.host_time_le _ (TcpLayerTopRecoverable.mem_subLog hx) ta hta)
          inc hinc_mem
      have hretI : rowI.timers.retransmit.val ≤ now.val ∧
          rowI.timers.retransmit.val < seq.FAR.val := by
        rw [keptIdleFields.timers_retransmit]; exact hbr.retransmit_due
      have rowClock : rowI.now.val = now.val := congrArg UScalar.val keptIdleFields.now
      have noRetryI : earliestRtoPosition inc.agreed (entries inc.log) = none :=
        noRetry inc (by rw [hcs]; simp)
      obtain ⟨hok', hno'⟩ :=
        TcpLayerTopTimersTickEcnRfc.ecn_release_ok hmI hftI hntwI
          noRetryI hretI hok hevt
      have hpair : inc.pair = p := (hmI.pair_eq hftI).symm.trans (by rw [keptIdleFields.ends])
      set inc' := extendLast inc (.entry (.timerExpired now.val)) with hinc'
      have hpr : inc'.proto = inc.proto := TcpLayerTopTimersTickEcnRfc.proto_extendLast_timer inc now.val
      have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ [e0])) (csSnoc cs nm pre inc (.entry (.timerExpired now.val))) (tcpCookieTags cookieKey) := by
        rw [toHostLog_append]
        exact TcpLayerTopTimersTickReads.hostReads_append_tick_reopens hR hnm hcs (t := now.val) hpair.symm
          [.timerExpired now.val]
          (fun ev hev ta hta => by rw [← hnow]; exact hci.host_time_le ev hev ta hta)
          (fun e he => by obtain rfl := List.mem_singleton.mp he; rfl)
          (fun e he => by obtain rfl := List.mem_singleton.mp he; trivial)
          (fun _ he => by cases List.mem_singleton.mp he)
          (fun hend => by
            change ended inc'.proto = true at hend
            rw [hpr, hmI.not_ended] at hend
            cases hend)
          hRows.handOffs_complete (fun _ he => by cases List.mem_singleton.mp he) hok'
      -- the release, with the expiry logged
      have hrm2 : ∀ mask' : U8,
          r2 = { rowI with
            incarnation.cold_mask := mask',
            incarnation.timers := { rowI.timers with retransmit := seq.FAR },
            incarnation.ecn := TcpLayerTier1.releasedEcn rowI } →
          ∀ w : U64, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [e0]) nm
            { r2 with incarnation.timers := { r2.timers with wake := w } } inc' := by
        intro mask' heq w
        obtain ⟨net, _, _, htr⟩ := hok
        have hcl := cong_clean_of_row hmI hissI hunaI hmwI htr
        have hnm' : nm ∈ names (toHostLog
            (l ++ [.host (.conn nm ⟨some inc.pair, none, .entry (.timerExpired now.val)⟩)])) := by
          rw [toHostLog_append]
          exact TcpLayerTopTimersTickLogParts.names_subset_append _ _ hnm
        have hnoHold : rowI.send.una = rowI.send.iss → rowI.ecn.timer_hold = false := by
          intro hu
          rw [keptIdleFields.send] at hu
          rw [keptIdleFields.ecn]
          exact (hguard ((hRows.syn_una_iss_sync at_ row hslot hft).2 hu) hu).1
        have hfinI : HasFourTuple rowI.state → ∀ at' : U64, rowI.send.fin = conn.Fin.Sent at' →
            rowI.send.iss.val < at'.val ∧ at'.val < rowI.send.max.val := by
          rw [keptIdleFields.send]
          exact fun _ => hfinPast hft
        have hx := TcpLayerTopTimersTickBridges.rmi_ecn_hold_clear_expired (mask := mask') (now := now) hmI (ne_listen_of_ft hftI) (fun _ => hissI)
          hunaI (by rw [keptIdleFields.ecn]; exact hbr.timer_held) hnoHold hfinI noRetryI hcl hno' hnm'
        rw [hpair] at hx
        rw [heq]
        exact rmi_wake_set w hx
      obtain ⟨w, _, hw⟩ := TcpEffect.settle_exists r2.timers
      have past : row.send.una ≠ row.send.iss := fun start => nomatch hbr.timer_held.symm.trans
        (hguard ((hRows.syn_una_iss_sync at_ row hslot hft).2 start) start).1
      have hC := (TcpLayerTopTimersTickEcnSlot.slotInv_ecn_release (es := [e0])
        (cs' := csSnoc cs nm pre inc (.entry (.timerExpired now.val))) (inc := inc) (inc' := inc')
        bR bM eR eM hB hftI hunaI (by rw [keptIdleFields.send]; exact past) keptIdleFields.owes (Or.inl rfl) hr2 hw (by rw [hid]; exact hcs)
        (by rw [hid]; simp [csSnoc, hinc']) rfl hpr
        (TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired now.val)) trivial rowClock.le
        (hretI.1.trans rowClock.ge) (by exact_flag hno')
        (fun mask' heq => by rw [hid]; exact hrm2 mask' heq w)).1
      have hT := slotInv_tick_tail hC (show HasFourTuple r2.state by rw [k1]; exact hft) k9
        (tick_ack_cases hack_s) hpers hwt
      refine ⟨csSnoc cs nm pre inc (.entry (.timerExpired now.val)), inc', hR',
        fun n hn => by unfold csSnoc; exact ite_eq_right hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨pre, inc, hcs, ?_, rfl, rfl, rfl, rfl⟩
        change csSnoc cs nm pre inc (.entry (.timerExpired now.val)) nm = pre ++ [inc']
        simp [csSnoc, hinc']
      · exact hRows.reopen_no_syn_data nm hnm inc hinc_mem
      · intro hns
        have he := ended_of_nextStart_listen inc'.toConn hns
        change ended inc'.proto = true at he
        rw [hpr, hmI.not_ended] at he
        cases he
      · rw [hpr]
        exact hRows.all_syns_ws nm hnm inc hinc_mem
      · have hT1 : SlotInv laws config key cookieKey deviceMtu (csSnoc cs nm pre inc (.entry (.timerExpired now.val)))
            (l ++ [e0]) s.clock s.reports_owed s.advice_owed at_ row1 := by
          rw [hrow1]; exact hT
        exact slotInv_host hT1 hup.clock raiseFlags_ro raiseFlags_ao
      · intro hc
        exact absurd (g1.symm.trans hc) (ne_closed_of_ft hft)
      · intro _
        rw [hrow1]
        exact rmi_tick_tail_of (row := { r2 with incarnation.timers := { r2.timers with wake := w } })
          (hrm2 r2.cold_mask (by rw [hr2eq]) w) (tick_ack_cases hack_s)
      · refine ⟨fun post postReads postRows => ?_, ?_⟩
        rotate_left
        · exact ⟨pre, inc, hcs, by simp [csSnoc]⟩
        let postCs := csSnoc cs nm pre inc (.entry (.timerExpired now.val))
        have changed :
            TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s installed cs postCs l [e0]
              s.clock.val at_ row row1 pre inc inc' := by
          refine
            { slot := hslot, at_row := hup.at_row, count := hup.count, other := hup.other,
              generation_eq := g2, cs_nm := hcs, cs'_nm := ?_, cs'_other := ?_,
              start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl, match0 := hm,
              quiet := ?_, clk_le := by rw [hup.clock], reports_owed := raiseFlags_ro }
          · change postCs nm = pre ++ [inc']
            unfold postCs csSnoc
            rw [ite_eq_left rfl, hinc']
          · intro n other
            unfold postCs csSnoc
            exact ite_eq_right other
          · intro tagged found
            change tagged ∈ [HostEv.conn nm x0] at found
            obtain rfl := List.mem_singleton.1 found
            exact ⟨x0, rfl, rfl, by rw [hnow]; rfl⟩
        have timed := TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step
          (reduced := false) hRel hR hRows post postReads postRows changed hup.clock
          (ne_closed_of_ft hft) g1 hpr atClock own (by
            intro event member t feedback
            obtain rfl := List.mem_singleton.mp member
            simp [e0])
        simpa only [hnow] using timed.2.2

/-- The ECN release case of the arrival tick, with the exact slot write-back. -/
theorem tick_row_out_ecn_release_with_last {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (release : TickEcnRelease row now)
    (noHandoff : row.retrans.first_handoff = .None)
    (noRetry : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      earliestRtoPosition inc.agreed (entries inc.log) = none)
    (hguard : TcpLayerTopRowReads.IssGuard row) (hfinPast : TcpLayerTopRowReads.FinPastIss row)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := if now > row.now then now else row.now }
      now = ok row1)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧ TickFrame mem s s' at_ ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        row1.generation = row.generation ∧ SlotSome mem s' at_ row1 ∧
        (∃ pre inc, cs (slotRecordId at_ row) = pre ++ [inc] ∧
          ((row.state = .TimeWait ∧ cs' (slotRecordId at_ row) = pre ++ [inc]) ∨
          (row.state ≠ .TimeWait ∧ cs' (slotRecordId at_ row) =
            pre ++ [extendLast inc (.entry (.timerExpired now.val))]))) := by
  obtain ⟨⟨es, atNow, own, timed, kept, cs', reads, rows, notBefore, due, off, lastLog⟩, gen, _,
      state⟩ :=
    tick_row_ecn_release_rel_with_last rel hR hRows oldNotBefore oldDue clock slot read release noHandoff noRetry hguard hfinPast run
  have step : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simpa [TickRun, release.wake_due] using run
  have result := tick_row_out_of_due slot read (Or.inl release.wake_due) step (Or.inl state)
    ⟨es, kept, atNow, own_of_timerMade own⟩ tick
  rw [tick_row_for_take_spec mem s at_ now row row1 back read step] at tick
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj tick)
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) read
  exact ⟨result, es, kept, atNow, own, timed, tickFrame_of_slotUpdate hup rfl rfl,
    cs', reads, rows, notBefore, due, off, gen, (slot_cases hup slot at_ row1).2 (Or.inl ⟨rfl, rfl⟩),
    lastLog⟩

theorem tick_row_out_ecn_release_with_records {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (release : TickEcnRelease row now)
    (noHandoff : row.retrans.first_handoff = .None)
    (noRetry : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      earliestRtoPosition inc.agreed (entries inc.log) = none)
    (hguard : TcpLayerTopRowReads.IssGuard row) (hfinPast : TcpLayerTopRowReads.FinPastIss row)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := if now > row.now then now else row.now }
      now = ok row1)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧ TickFrame mem s s' at_ ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, kept, atNow, own, timed, frame, cs', reads, rows, notBefore, due, off, _⟩ :=
    tick_row_out_ecn_release_with_last rel hR hRows oldNotBefore oldDue clock slot read release
      noHandoff noRetry hguard hfinPast run tick
  exact ⟨out, es, kept, atNow, own, timed, frame, cs', reads, rows, notBefore, due, off⟩

end

#print axioms tick_row_ecn_release_rel_with_last
#print axioms tick_row_out_ecn_release_with_last
#print axioms tick_row_out_ecn_release_with_records

end TcpLayerTopTimersTickEcnRel
