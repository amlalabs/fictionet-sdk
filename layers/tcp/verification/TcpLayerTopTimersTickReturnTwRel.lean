import TcpLayerTopTimersTickReturnTwClose

/-! # Phase 4 (`TcpLayerTopTimersTickReturnTwRel`): the arrival tick of an R2 return to TIME-WAIT

RFC 9293 section 3.6.1 (MAY-2), RFC 6191 and section 3.8.3: the arrival tick
(`Tcp.tick_row_for_take`) of a SYN-RECEIVED row reopened from TIME-WAIT whose SYN,ACK went
unacknowledged until R2 (`ReturnTimeWait`). `Conn::tick` takes the R1 marks and
`restore_time_wait` puts the saved TIME-WAIT connection back
(`TcpLayerTopTimersTickReturnRun.tick_return_tw_run`); when that TIME-WAIT's 2 MSL already ran
out by `now`, the tick deletes the row at once. `tick_row_for_take` writes the row back.

`tick_return_tw_rel`: `TcpTopRel` holds of the host `tick_row_for_take` returns, the log grown
by the return's events (the R1 negative advice, the R1 report when fresh, the expiry, the
deletion `toListenTimeout`) and, for the immediate close, the TIME-WAIT expiry's events; all at
the host clock and all the host's own. The slot holds the TIME-WAIT row (`closed = false`) or
the CLOSED row (`closed = true`).

The named premise `hsyn_pa` is derived by the public row-output wrapper.
The saved predecessor invariant supplies its path MTU bounds.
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
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Hit_of_r2Hit idleKept_eq)
open TcpLayerTopTimersTickReturnTwSlot (twOf twOf_of_marked)
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerTopTimersTickReturnTwClose (saved_restore_of_slot)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnTwRel

section

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The arrival tick of an R2 return to TIME-WAIT**, with the record witness's last log for
the slot when the TIME-WAIT row is kept: the TIME-WAIT log `prev` resumed after the reopened
log `inc` (`resumedNext prev inc`), the record's last two logs before the return. -/
theorem tick_return_tw_rel_with_timing_records {s s' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnTimeWait row now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧
      (row1.state = .TimeWait ∨ row1.state = .Closed) ∧
      SlotSome mem s' at_ row1 ∧ (closed = true ↔ row1.state = .Closed) ∧
      (es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∨
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          (row1.state = .TimeWait → ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
            (cs' (slotRecordId at_ row1)).getLast? =
              some (TcpLayerTopHandshakeSynRecvResumed.resumedNext prev inc)) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨⟨hst, hwake, hno, hrt, hmax, hr2⟩, hftw, hact⟩ := hdue
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdueBefore hslot
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises hS hft
  -- the run of `Conn::tick`
  have hbump : (if now > row.now then now else row.now).val ≤ now.val := by split <;> omega
  obtain ⟨rowI, rowR1, self1, hk, hmark, hres, hcl, hkeep⟩ := tick_return_tw_run _ _ _ _
    { row with now := if now > row.now then now else row.now } row1 now hbump
    ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
    ⟨⟨hst, hwake, hno, hrt, hmax, hr2⟩, hftw, hact⟩ hrun
  obtain ⟨kao, kaf, ka, ut, it, wt, hrI⟩ := idleKept_eq hk
  have fresh : TcpLayerTopTimersTickReturnRows.r1Fresh rowI =
      TcpLayerTopTimersTickReturnRows.r1Fresh row := by
    rw [hrI]; rfl
  have hr1hit : R1Hit rowI now := by
    rw [hrI]
    exact r1Hit_of_r2Hit hr2
  obtain ⟨saved, savedRead⟩ := Option.isSome_iff_exists.mp hact
  obtain ⟨sameEnds, savedNative⟩ := saved_restore_of_slot hS hst hftw savedRead
  have hnoProbe := savedNative.probe_clear
  have present : rowR1.reopen.saved = some saved := by
    rw [marked_restore_saved hk hmark]
    exact savedRead
  have restoredMask : ColdMaskSound self1 :=
    TcpLayerTopTimersTickReturnTwLog.restore_time_wait_cold _ _ _ _ _ _
      (by rw [present]; rfl) hres
  obtain ⟨mask, restoreRun, hmask⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec _ _ _ _ rowR1 saved present
  have hX : self1 = twOf rowI saved mask :=
    (ok_inj (hres.symm.trans restoreRun)).trans (twOf_of_marked saved mask hmark hr1hit)
  subst self1
  have hmask' : (mask.val &&& conn.COLD_DEFERRED.val) =
      (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    refine hmask.trans ?_
    rw [hmark.1 hr1hit]
    exact (TcpLayerTopTimersTickRto.r1_cold_mask_deferred rowI.retrans.r1_advised
      (TcpLayerTopTimersTickRto.clearLimitedTransmit rowI).incarnation.cold_mask).trans
      (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred rowI)
  have hk' : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now := hk
  -- `tick_row_for_take` writes the row back
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TickRun
    dsimp only
    have hc : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := Or.inl hwake
    simp only [hc, ↓reduceIte]
    exact hrun
  rw [tick_row_for_take_spec mem s at_ now row _ back hmut hTR] at htick
  have hup0 := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hslot' : SlotSome mem (raiseFlags row1 { s with rows := back (some row1) }) at_ row1 :=
    (slot_cases hup0 hslot at_ row1).2 (Or.inl ⟨rfl, rfl⟩)
  by_cases hd : TwDue (twOf rowI saved mask) now
  · -- the restored TIME-WAIT already ran out: the tick deletes the row
    have hcl1 := hcl hd
    obtain ⟨rs, row'', _, hcl', hrow'', _, _, _, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } }
    rw [hcl1] at hcl'
    obtain rfl := ok_inj hcl'
    have hfacts : row1.generation = row.generation ∧ row1.ends = row.ends ∧
        row1.state = .Closed := by
      subst hrow'' hrI; exact ⟨rfl, sameEnds, rfl⟩
    have hbtl : backToListen row.state row1.state = false := by rw [hst, hfacts.2.2]; rfl
    simp only [hbtl, Bool.false_eq_true, ↓reduceIte] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    obtain ⟨es, hrel, hat, hown, suffix, post⟩ := TcpLayerTopTimersTickReturnTwClose.return_tw_close_step_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hst hftw hmax retry hr2
      hno hk' savedRead hnoProbe restoredMask hd hcl1 hrt hsyn_pa
    simp only [fresh] at suffix
    obtain ⟨postCs, postReads, postRows, postNb, postDue, sameOther, timing⟩ := post
    refine ⟨es, hrel, hat, hown, hfacts.1, hfacts.2.1, Or.inr hfacts.2.2, hslot', ?_, Or.inr suffix,
      postCs, postReads, postRows, postNb, postDue, sameOther,
      fun hTw => absurd (hfacts.2.2.symm.trans hTw) (fun h0 => by cases h0), timing⟩
    rw [hfacts.2.2]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · -- the restored TIME-WAIT is kept
    have h1 := hkeep hd
    subst h1
    have hfacts : (twOf rowI saved mask).generation = row.generation ∧
        (twOf rowI saved mask).ends = row.ends ∧
        (twOf rowI saved mask).state = .TimeWait := by
      subst hrI; exact ⟨rfl, sameEnds, rfl⟩
    have hbtl : backToListen row.state (twOf rowI saved mask).state = false := by
      rw [hst, hfacts.2.2]; rfl
    simp only [hbtl, Bool.false_eq_true, ↓reduceIte] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    obtain ⟨⟨hrel, hat, hown, post⟩, timing⟩ :=
      TcpLayerTopTimersTickReturnTwStep.return_tw_keep_step_onTime_records hRel hR hRows hnb hdueBefore hnow hslot hmut hst hftw hmax retry hr2 hno hk'
      savedRead hnoProbe (fun h0 => by rw [hmask'] at h0; exact h0) restoredMask (fun _ => hd) hrt hsyn_pa
    obtain ⟨postCs, postReads, postRows, postNb, postDue, sameOther, lastLog⟩ := post
    refine ⟨_, hrel, hat, hown, hfacts.1, hfacts.2.1, Or.inl hfacts.2.2, hslot', ?_, Or.inl (by rw [fresh]),
      postCs, postReads, postRows, postNb, postDue, sameOther, fun _ => lastLog, timing⟩
    rw [hfacts.2.2]
    exact ⟨fun h0 => (by cases h0), fun h0 => (by cases h0)⟩


/-- **The arrival tick of an R2 return to TIME-WAIT.** -/
theorem tick_return_tw_rel_with_timing {s s' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnTimeWait row now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧
      (row1.state = .TimeWait ∨ row1.state = .Closed) ∧
      SlotSome mem s' at_ row1 ∧ (closed = true ↔ row1.state = .Closed) ∧
      (es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∨
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨es, relation, atNow, own, generation, ends, state, slot, closedState,
    suffix, postCs, postReads, postRows, postNb, postDue, sameOther, _, timing⟩ :=
    tick_return_tw_rel_with_timing_records hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue
      htick retry hsyn_pa
  exact ⟨es, relation, atNow, own, generation, ends, state, slot, closedState,
    suffix, postCs, postReads, postRows, postNb, postDue, sameOther, timing⟩

theorem tick_return_tw_rel_with_reads {s s' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnTimeWait row now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧
      (row1.state = .TimeWait ∨ row1.state = .Closed) ∧
      SlotSome mem s' at_ row1 ∧ (closed = true ↔ row1.state = .Closed) ∧
      (es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∨
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, relation, atNow, own, generation, ends, state, slot, closedState,
    suffix, postCs, postReads, postRows, postNb, postDue, sameOther, _⟩ :=
    tick_return_tw_rel_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue htick retry hsyn_pa
  exact ⟨es, relation, atNow, own, generation, ends, state, slot, closedState,
    suffix, postCs, postReads, postRows, postNb, postDue, sameOther⟩

#print axioms tick_return_tw_rel_with_timing_records
#print axioms tick_return_tw_rel_with_timing


theorem tick_return_tw_rel {s s' : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnTimeWait row now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (retry : ∀ records,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) records →
      SynRetryMatches (cs := records) at_ row)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧
      (row1.state = .TimeWait ∨ row1.state = .Closed) ∧
      SlotSome mem s' at_ row1 ∧ (closed = true ↔ row1.state = .Closed)  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  obtain ⟨es, relation, atNow, own, generation, ends, state, slot, closed, _, _⟩ :=
    tick_return_tw_rel_with_reads hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue htick (retry cs hR) hsyn_pa
  exact ⟨es, relation, atNow, own, generation, ends, state, slot, closed⟩

#print axioms tick_return_tw_rel_with_reads

end

end TcpLayerTopTimersTickReturnTwRel

#print axioms TcpLayerTopTimersTickReturnTwRel.tick_return_tw_rel
