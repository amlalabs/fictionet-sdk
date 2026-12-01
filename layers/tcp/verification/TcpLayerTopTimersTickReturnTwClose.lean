import TcpLayerTopTimersTickReturnTwStep
import TcpLayerTopTimersTickCloseTw
import TcpLayerTopTimersTickCloseRow

/-! # Phase 4 (`TcpLayerTopTimersTickReturnTwClose`): an R2 return to a TIME-WAIT already run out

RFC 9293 section 3.6.1 (MAY-2), RFC 6191 and RFC 9293 section 3.10.7.4 (2 MSL): when the
2 MSL of the TIME-WAIT an R2 return restores ran out by `now`, `Conn::tick` deletes the
restored row at once (`close_row`, report `Normal`).

`return_tw_close_step`: the host `tick_row_for_take` returns keeps `TcpTopRel`. The proof
composes the two steps the tick takes:

* the return to TIME-WAIT (`TcpLayerTopTimersTickReturnTwStep.return_tw_keep_step`), on the
  host with the restored row written back;
* the TIME-WAIT expiry of that row (`TcpLayerTopTimersTickCloseTw.tick_row_tw_rel`), whose
  tick on the restored row computes the same `close_row`;

and the host the second step leaves is the host `tick_row_for_take` returns, up to the slot
store (Frame A, `TcpLayerTopTimersTickFrame.rel_of_slot_update`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnListenStep (retEvs SynRetryMatches)
open TcpLayerTopTimersTickReturnTwSlot (twOf)
open TcpLayerTopTimersTickReturnTwStep (return_tw_keep_step)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnTwClose

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The selected saved incarnation supplies its four-tuple and restoration facts. -/
theorem saved_restore_of_slot {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {at_ : Usize} {row : conn.Conn Bf Rn}
    {saved : conn.Incarnation} (slot : SlotInv laws config key cs l clk ro ao at_ row)
    (hst : row.state = .SynReceived) (hftw : row.reopen.from_tw = true)
    (present : row.reopen.saved = some saved) :
    saved.ends = row.ends ∧ SavedRestoreWf saved row.now.val := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fourTuple⟩ := slot.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, inc, last, matchInc, _⟩ := fourTuple hft
  obtain ⟨_, _, actual, _, _, actualRead, _, body, -⟩ := slot.reopen_saved_sync inc
    ⟨(by rw [hst]; exact fun h0 => by cases h0), last, matchInc⟩ hftw
  have same := Option.some.inj (actualRead.symm.trans present)
  subst actual
  unfold ReopenBody at body
  dsimp only at body
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, sameEnds, restore, _⟩ := body
  exact ⟨sameEnds, restore⟩

/-- A restored incarnation retains the four-tuple of the row that saved it. -/
theorem saved_ends_of_slot {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {at_ : Usize} {row : conn.Conn Bf Rn}
    {saved : conn.Incarnation} (slot : SlotInv laws config key cs l clk ro ao at_ row)
    (hst : row.state = .SynReceived) (hftw : row.reopen.from_tw = true)
    (present : row.reopen.saved = some saved) : saved.ends = row.ends :=
  (saved_restore_of_slot slot hst hftw present).1

/-- `close_row` reads the cold mask of the restored row only through
`cold_mask &&& ~~~(COLD_DEFERRED ||| COLD_IW)`. -/
theorem closedRow_twOf_mask (rI : conn.Conn Bf Rn) (saved : conn.Incarnation)
    (m1 m2 : U8) (rep : conn.Reports)
    (h : (m1 &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) =
      (m2 &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))) :
    TcpLayerTopCloseSpec.closedRow { twOf rI saved m1 with reports := rep } =
      TcpLayerTopCloseSpec.closedRow { twOf rI saved m2 with reports := rep } := by
  simp only [TcpLayerTopCloseSpec.closedRow, TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow, h]

/-- The restored row with `COLD_DEFERRED` and `COLD_IW` cleared keeps `ColdMaskSound`. -/
theorem twOf_clear_cold (rI : conn.Conn Bf Rn) (saved : conn.Incarnation) (mask : U8)
    (h : ColdMaskSound (twOf rI saved mask)) :
    ColdMaskSound (twOf rI saved (mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))) := by
  obtain ⟨_, htx, hrx⟩ := TcpLayerTopInv.clear_deferred_iw_bits mask
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · change ((mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) ≠ 0
    rw [htx]; exact h.1 ht
  · change ((mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) ≠ 0
    rw [hrx]; exact h.2 hr

/-- `return_tw_close_step_with_timing` for a restored row whose `COLD_DEFERRED` bit is clear. -/
theorem return_tw_close_step_with_timing_of {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {saved : conn.Incarnation} {mask : U8}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (present : row.reopen.saved = some saved)
    (hnoProbe : saved.keep_alive_owed = .No)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hclear : (mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold : ColdMaskSound (twOf rowI saved mask))
    (hdue1 : TwDue (twOf rowI saved mask) now)
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok row1)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      es = retEvs at_ row now (r1Fresh rowI) ++
        (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧ DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨⟨hrel1, hat1, hown1, cs1, hR1, hRows1, hnb1, hdueBefore1, other1⟩, timing1⟩ :=
    TcpLayerTopTimersTickReturnTwStep.return_tw_keep_step_onTime hRel hR hRows hnb hdueBefore hnow hslot hmut hst hftw hmax retry hr2 hno
    hk present hnoProbe hmask hcold (fun hb => absurd hclear hb) hrt hsyn_pa
  obtain ⟨kao, kaf, ka, ut, it, wt, rfl⟩ := idleKept_eq hk
  set rI : conn.Conn Bf Rn := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn) with
    incarnation.keep_alive_owed := kao, incarnation.keep_alive_from := kaf,
    incarnation.timers := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn).timers with idle := it, wake := wt },
    incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } with hrI_def
  -- the host with the restored row written back
  have hup1 := slotUpdate_raise (laws := laws) (row1 := twOf rI saved mask) hmut
  have hslot1 := (slot_cases hup1 hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨o, back1, hrd1, hmut1⟩ := laws.rows.1
    (raiseFlags (twOf rI saved mask) { s with rows := back (some (twOf rI saved mask)) }).rows
    at_
  obtain rfl : o = some (twOf rI saved mask) := ok_inj (hrd1.symm.trans hup1.at_row)
  -- its tick computes the same `close_row`
  have hS1 := slotInv_of_invs hrel1.clock_inv hrel1.host_queue hRows1 hnb1 hdueBefore1 hslot1
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises hS1 trivial
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (twOf rI saved mask) now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  obtain ⟨row', htick', _, htwb, _⟩ := hspec
  have hite : (if (twOf rI saved mask).now.val < now.val then now
      else (twOf rI saved mask).now) = (twOf rI saved mask).now := by
    show (if now.val < now.val then now else now) = now
    exact ite_self now
  have he : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ twOf rI saved mask with
          now := if (twOf rI saved mask).now.val < now.val then now
            else (twOf rI saved mask).now } : conn.Conn Bf Rn) with
        owes := true,
        reports := { (twOf rI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok row' := htwb hdue1
  rw [hite] at he
  have hrow' : row1 = row' := ok_inj (hcl.symm.trans he)
  subst hrow'
  have hrun1 : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rI saved mask with
        now := if now > (twOf rI saved mask).now then now else (twOf rI saved mask).now }
      now = ok row1 := by
    rw [output_tick_bumped]; exact htick'
  -- the expiry of the restored TIME-WAIT
  obtain ⟨es2, hrel2, hat2, hown2, _, _, _, suffix2, cs2, hR2, hRows2, hnb2, hdueBefore2, other2, timing2⟩ :=
    TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing hrel1 hR1 hRows1 hnb1 hdueBefore1
      hnow hslot1 hmut1 hrun1 hdue1
  -- the reports and advice the deleted row still owes
  obtain ⟨rs, row'', _, hcl', hrow'', _, _, _, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { twOf rI saved mask with
      reports := { (twOf rI saved mask).reports with
        close := conn.CloseReport.Normal, pending := true } }
  rw [hcl] at hcl'
  obtain rfl := ok_inj hcl'
  have hpend1 : row1.reports.pending = true := by subst hrow''; rfl
  have hadv1 : row1.retrans.negative_advice_owed = true := by subst hrow''; rfl
  -- Frame A: the host the expiry leaves is the host `tick_row_for_take` returns
  have hupA := slotUpdate_raise (laws := laws) (row1 := row1) hmut1
  have hslotA := (slot_cases hupA hslot1 at_ row1).2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hcntB, hreadB⟩ := laws.rows.2.1 s.rows at_ row back hmut row1
  obtain ⟨hcntA, hreadA⟩ := laws.rows.2.1 _ at_ _ back1 hmut1 row1
  have hupAB : SlotUpdate mem
      (raiseFlags row1
        { raiseFlags (twOf rI saved mask) { s with rows := back (some (twOf rI saved mask)) }
          with rows := back1 (some row1) })
      (raiseFlags row1 { s with rows := back (some row1) }) at_ row1 :=
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl
      count := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some row1)) =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back1 (some row1))
        rw [hcntB, hcntA]
        exact hup1.count.symm
      other := fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row1)) j
        rw [hreadB j, hreadA j]
        simp only [hj, ↓reduceIte]
        exact (hup1.other j hj).symm
      at_row := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) at_ = _
        rw [hreadB at_]
        simp }
  have hroB : (raiseFlags row1
      ({ s with rows := back (some row1) } : Tcp M Bf Rn Rw Ow)).reports_owed = true := by
    simp only [raiseFlags, hpend1, Bool.true_or]
  have haoB : (raiseFlags row1
      ({ s with rows := back (some row1) } : Tcp M Bf Rn Rw Ow)).advice_owed = true := by
    simp only [raiseFlags, hadv1, Bool.true_or]
  have framed3 := rel_of_slot_update_with_records hrel2 hR2 hRows2 hnb2 hdueBefore2 hslotA hupAB (fun _ => hroB) (fun _ => haoB) rfl rfl rfl
    rfl rfl rfl rfl rfl (fun _ hm => hm)
    (fun hS => slotInv_host hS rfl (fun _ => hroB) (fun _ => haoB))
  refine ⟨retEvs at_ row now (r1Fresh rI) ++ es2,
    by rw [← List.append_assoc]; exact framed3.1,
    (fun e he => ?_), (fun e he => ?_), ?_, ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact hat1 e he
    · exact hat2 e he
  · rcases List.mem_append.1 he with he | he
    · exact hown1 e he
    · exact hown2 e he

  · rw [suffix2]
    have sameEnds := saved_ends_of_slot
      (slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdueBefore hslot) hst hftw present
    have restoredEnds : (twOf rI saved mask).ends = row.ends := sameEnds
    rw [restoredEnds]
    rfl
  · refine ⟨cs2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using hR2
    · simpa only [List.append_assoc] using framed3.2.1
    · simpa only [List.append_assoc] using framed3.2.2.1
    · simpa only [List.append_assoc] using framed3.2.2.2
    · intro n different
      exact (other2 n different).trans (other1 n different)
    · intro recoverable
      simpa only [List.append_assoc] using timing2 (timing1 recoverable)

/-- **An R2 return to a TIME-WAIT whose 2 MSL already ran out.** -/
theorem return_tw_close_step_with_timing {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {saved : conn.Incarnation} {mask : U8}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (present : row.reopen.saved = some saved)
    (hnoProbe : saved.keep_alive_owed = .No)
    (hcold : ColdMaskSound (twOf rowI saved mask))
    (hdue1 : TwDue (twOf rowI saved mask) now)
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok row1)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      es = retEvs at_ row now (r1Fresh rowI) ++
        (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧ DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  -- The step goes through the restored row with `COLD_DEFERRED` and `COLD_IW` already clear,
  -- as `close_row` leaves them: the closed row is the same.
  have hbits := TcpLayerTopInv.clear_deferred_iw_bits mask
  have hcl' : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved (mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok row1 := by
    rw [TcpLayerTopCloseSpec.close_row_spec]
    rw [TcpLayerTopCloseSpec.close_row_spec] at hcl
    rw [← hcl, closedRow_twOf_mask rowI saved _ mask _ (TcpLayerTopInv.clear_deferred_iw_idem mask)]
  exact return_tw_close_step_with_timing_of (mask := mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))
    hRel hR hRows hnb hdueBefore hnow hslot hmut hst hftw hmax retry hr2 hno hk present hnoProbe
    (fun h0 => absurd hbits.1 h0) hbits.1 (twOf_clear_cold rowI saved mask hcold) hdue1 hcl' hrt hsyn_pa

theorem return_tw_close_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {saved : conn.Incarnation} {mask : U8}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (present : row.reopen.saved = some saved)
    (hnoProbe : saved.keep_alive_owed = .No)
    (hcold : ColdMaskSound (twOf rowI saved mask))
    (hdue1 : TwDue (twOf rowI saved mask) now)
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok row1)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      es = retEvs at_ row now (r1Fresh rowI) ++
        (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧ DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb, postDue,
    sameOther, _⟩ := return_tw_close_step_with_timing hRel hR hRows hnb hdueBefore hnow
      hslot hmut hst hftw hmax retry hr2 hno hk present hnoProbe hcold hdue1 hcl hrt hsyn_pa
  exact ⟨es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb, postDue, sameOther⟩


end

end TcpLayerTopTimersTickReturnTwClose

#print axioms TcpLayerTopTimersTickReturnTwClose.return_tw_close_step_with_timing
#print axioms TcpLayerTopTimersTickReturnTwClose.return_tw_close_step
