import TcpLayerTopTimersTickCloseRow

/-! # Phase 4 (`TcpLayerTopTimersTickCloseTw`): the TIME-WAIT close of a row tick

`Conn::tick` (`layers/tcp/src/output.rs` `pub fn tick`) at `now` on a TIME-WAIT row
whose 2 MSL timer is reached (`time_wait_due`: `timers.time_wait` reached, or
`now = FAR` with `reopen.tw_at_far`) queues the normal close report and deletes the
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
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersCloseRfc
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseTw

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The TIME-WAIT close of a row tick.** -/
theorem tick_row_tw_rel_with_timing {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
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
       (now = seq.FAR ∧ row.reopen.tw_at_far = true))) :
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
  rw [output_tick_bumped] at hrun
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := tick_premises hS hft
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  obtain ⟨row', htick, _, htwb, _⟩ := hspec
  rw [hrun] at htick
  have h1 : row1 = row' := ok_inj htick
  subst h1
  obtain ⟨rs, row'', _, hcl, hrow, hdef, htwf, hftw, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { ({ row with now := if row.now.val < now.val then now else row.now } : conn.Conn Bf Rn) with
      owes := true,
      reports := { row.reports with close := conn.CloseReport.Normal, pending := true } }
  have h2 : row1 = row'' := ok_inj ((htwb htw).symm.trans hcl)
  subst h2
  have hclk : row1.now.val ≤ s.clock.val := by
    rw [hrow]; exact bumped_le hnow (hRel.clock_inv.row_now_le at_ row hslot)
  have hcause : CloseCause.timeWaitDone ≠ .toListenTimeout := fun h0 => by cases h0
  obtain ⟨hrel, hat, hown, post⟩ := tick_close_rel_with_timing (row := row) (row1 := row1)
    (adv := false) (fresh := false) (expired := false)
    (cause := .timeWaitDone) (r := .closedNormally) (crRow := .Normal)
    hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
    (by rw [hrow]) (Or.inl ⟨rfl, rfl⟩) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
    (by rw [hrow]) (by rw [hrow]) (by rw [hrow]; simp) hcause
    (fun cs hold cs' l' => by
      obtain ⟨hrw, hsw, _, _, _, _, hsb, hri, _⟩ := hold.slot_wf
      have hcm := hold.cold_mask_sound
      exact slotInv_closed (row0 := row) (row1 := row1) hold hft (by rw [hrow]) hclk
        (fun h0 => (Bool.or_eq_false_iff.1 h0).1) (fun h0 => (Bool.or_eq_false_iff.1 h0).1)
        (coldMaskSound_closed (row0 := row) (row1 := row1) (by rw [hrow])
          (fun hc => hcm.1 (coldTx_close_row (row := row) (row1 := row1) hc (by rw [hrow])
            (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
            (by rw [hrow]) (by simp [hrow]) (by rw [hrow])))
          (fun hc => hcm.2 (coldRx_close_row (row := row) (row1 := row1) hc (by rw [hrow])
            (by rw [hrow]) (by simp [hrow]) (by rw [hrow]; exact hftw) (by rw [hrow])
            (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]))))
        (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
        (by rw [hrow]; exact hrw) (by rw [hrow]; exact hsw) (by rw [hrow]; exact hsb)
        (by rw [hrow]; exact hri)
        (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
        (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
        (by rw [hrow]) (by subst hrow; rfl) (by rw [hrow]) hdef
        (by rw [hrow]; exact htwf) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
        (by rw [hrow]; exact ⟨hold.echo_negotiated.1, SavedEcho.inactive hftw⟩))
    (fun cs inc net hold hlast hrmi hnet htr0 htimes => by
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
  exact ⟨_, hrel, hat, hown, by rw [hrow], by rw [hrow], by rw [hrow], rfl, post⟩

theorem tick_row_tw_rel_with_reads {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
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
       (now = seq.FAR ∧ row.reopen.tw_at_far = true))) :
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

theorem tick_row_tw_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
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
       (now = seq.FAR ∧ row.reopen.tw_at_far = true))) :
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
