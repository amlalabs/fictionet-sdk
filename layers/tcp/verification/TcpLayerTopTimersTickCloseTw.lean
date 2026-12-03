import TcpLayerTopTimersTickCloseRel
import TcpLayerTopCloseSpec
import TcpLayerTopCloseHelpers

/-! # Phase 4 (`TcpLayerTopTimersTickCloseTw`): the TIME-WAIT close of a row tick

`Conn::tick` (`layers/tcp/src/output.rs` `pub fn tick`) at `now` on a TIME-WAIT row
whose 2 MSL timer is reached (`time_wait_due`: `timers.time_wait` reached, or
`now = FAR` with `incarnation.tw_at_far`) queues the normal close report and deletes the
TCB (`close_row`; RFC 9293 section 3.10.8, TIME-WAIT TIMEOUT: "delete the TCB,
enter the CLOSED state, and return"). The record logs
`timerCloseEntries t .timeWaitDone`: `.closed t .timeWaitDone` and the report
`.closedNormally`.

`tick_row_tw_rel`: the arrival tick of such a row keeps `TcpTopRel` with the log
grown by those two events, at the host clock, all the host's own.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersCloseRfc
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseTw

section

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem time_wait_closed_slot {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    {clock bumped : U64} {reports : conn.Reports} {ro ao : Bool}
    (slot : SlotInv laws config key cs l clock ro ao i row)
    (four : HasFourTuple row.state) (clockBound : bumped.val ≤ clock.val) :
    let closed := TcpLayerTopCloseSpec.closedRow { row with now := bumped, reports := reports }
    SlotInv laws config key cs' l' clock (closed.reports.pending || ro)
      (closed.retrans.negative_advice_owed || ao) i closed := by
  let closed := TcpLayerTopCloseSpec.closedRow { row with now := bumped, reports := reports }
  have cold : ColdMaskSound closed := by
    apply coldMaskSound_closed (row0 := row) (row1 := closed) rfl
    · intro tx
      apply slot.cold_mask_sound.1
      have readback : coldTx closed = (coldTx { row with incarnation.state := .Closed }) := rfl
      rw [readback] at tx
      simp only [coldTx, conn.Conn.state, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true,
        false_and, or_false] at tx ⊢
      tauto
    · intro rx
      apply slot.cold_mask_sound.2
      have readback : coldRx closed =
          coldRx { row with reopen := TcpLayerTopCloseSpec.reopenStateNoneVal } := rfl
      rw [readback] at rx
      simp only [coldRx, TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_eq_true, Bool.false_eq_true,
        or_false] at rx ⊢
      tauto
  have := slot.slot_wf.early_rows
  have := slot.slot_wf.recv_storage
  have := slot.slot_wf.sacked_rows
  have := slot.slot_wf.send_storage
  have recv := slot.slot_wf.recv_ring
  have send := slot.slot_wf.send_ring
  have sack := slot.slot_wf.sack_board
  have early := slot.slot_wf.early_runs
  exact slotInv_closed (row0 := row) (row1 := closed) slot four rfl clockBound
    (fun flag => (Bool.or_eq_false_iff.mp flag).1) (fun flag => (Bool.or_eq_false_iff.mp flag).1)
    cold rfl rfl rfl rfl recv send sack early rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw row.cold_mask).1
    rfl rfl rfl rfl

/-- Frame a TIME-WAIT close at its saved deadline, from the exact closed row. -/
theorem close_expired_time_wait_frame {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (actual : row1 = TcpLayerTopCloseSpec.closedRow
      { row with
        now := if row.now.val < now.val then now else row.now,
        reports := { row.reports with close := .Normal, pending := true } })
    (htw : row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeWaitDone .closedNormally).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  have hft : HasFourTuple row.state := by rw [htw.1]; trivial
  have hlive : row.state ≠ .Closed := by rw [htw.1]; exact fun h0 => by cases h0
  let bumped := if row.now.val < now.val then now else row.now
  have bumpedLe : bumped.val ≤ s.clock.val := by
    unfold bumped
    split
    · rw [hnow]
    · exact hRel.clock_inv.row_now_le at_ row hslot
  have hcause : CloseCause.timeWaitDone ≠ .toListenTimeout := fun h0 => by cases h0
  obtain ⟨hrel, hat, hown, post⟩ := tick_close_rel_with_timing (row := row) (row1 := row1)
    (adv := false) (fresh := false) (expired := false)
    (cause := .timeWaitDone) (r := .closedNormally) (crRow := .Normal)
    hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft
    (by rw [actual]) (by rw [actual]) (by rw [actual]) (by rw [actual]) (by rw [actual])
    (Or.inl ⟨rfl, rfl⟩) (by rw [actual]) (by rw [actual]) (by rw [actual])
    (by rw [actual]) (by rw [actual]) (by rw [actual]) (by
      rw [actual]
      change row.reports.r1 = (row.reports.r1 || false)
      rw [Bool.or_false]) hcause
    (fun _ equal => by cases equal)
    (fun _ hold _ _ => by
      rw [actual]
      exact time_wait_closed_slot hold hft bumpedLe)
    (fun _ inc net hold hlast hrmi _ htr0 htimes => by
      have hrfc := endpointTraceUntimed_and_noPending_append_timer_close
        (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened now.val .timeWaitDone htr0 hrmi.no_pending_obl
        htimes hrmi.no_abort_call ?_ trivial
      · exact ⟨hrfc.1, hrfc.2.1, hrfc.2.2.2.2.2.1, hrfc.2.2.2.2.2.2⟩
      · obtain ⟨hstw, _, hsla, _⟩ := hrmi.state_sync hft
        rw [htw.1] at hstw hsla
        obtain ⟨hexact, hfar⟩ := hold.time_wait_exact inc ⟨hlive, hlast, hrmi⟩ htw.1
        have hanchor : TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs ≤
            now.val := by
          rcases htw.2 with ⟨hle, hlt⟩ | ⟨hfn, htf⟩
          · generalize seq.FAR.val = F at hexact hlt
            omega
          · rw [hfar] at htf
            rw [hfn]
            exact le_of_eq (of_decide_eq_true htf)
        rw [proj_timerCloseEntries]
        exact validTraceUntimed_snoc_closed _ _ net 0 inc.agreed inc.proto now.val .timeWaitDone
          htr0.2.2.2.2.1 (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj htimes)
          hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort
          (fun h0 => by rw [hsla] at h0; cases h0) (fun _ _ => rfl) ⟨hstw, hanchor⟩)
  exact ⟨_, hrel, hat, hown, by rw [actual], by rw [actual], by rw [actual], rfl, post⟩

/-- The TIME-WAIT close of a row tick. -/
theorem tick_row_tw_rel_with_timing {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (htw : row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeWaitDone .closedNormally).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  rw [output_tick_bumped] at hrun
  have due : TcpLayerTopCloseSpec.isTimeWaitDue row now = true :=
    (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row now).mpr
      ⟨htw.1, htw.2.imp (fun finite => ⟨finite.2, finite.1⟩) id⟩
  let bumped := if row.now.val < now.val then now else row.now
  let reports := { row.reports with close := conn.CloseReport.Normal, pending := true }
  have nativeDue : conn.Conn.time_wait_due mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := bumped } now = ok true := by
    rw [TcpLayerTopCloseSpec.time_wait_due_spec]
    change ok (TcpLayerTopCloseSpec.isTimeWaitDue row now) = ok true
    rw [due]
  have closed := TcpLayerTopCloseSpec.tick_time_wait_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now nativeDue
  rw [hrun] at closed
  have actual : row1 = TcpLayerTopCloseSpec.closedRow { row with now := bumped, reports := reports } :=
    Result.ok_injective closed
  exact close_expired_time_wait_frame hRel hR hRows oldNotBefore oldDue
    hnow hslot hmut actual htw

theorem tick_row_tw_rel_with_reads {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (htw : row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeWaitDone .closedNormally).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, holds, atNow, own, gen, ends, state, events, cs', reads, rows, notBefore, due, other, _⟩ :=
    tick_row_tw_rel_with_timing hRel hR hRows oldNotBefore oldDue hnow hslot hmut hrun htw
  exact ⟨es, holds, atNow, own, gen, ends, state, events, cs', reads, rows, notBefore, due, other⟩

theorem tick_row_tw_rel {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (htw : row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed := by
  obtain ⟨cs, hR, hRows, oldNotBefore, oldDue⟩ := hRel.witness
  obtain ⟨es, relation, atNow, own, generation, ends, closed, _, _⟩ :=
    tick_row_tw_rel_with_reads hRel hR hRows oldNotBefore oldDue hnow hslot hmut hrun htw
  exact ⟨es, relation, atNow, own, generation, ends, closed⟩

#print axioms tick_row_tw_rel_with_timing
#print axioms tick_row_tw_rel_with_reads


end

end TcpLayerTopTimersTickCloseTw
