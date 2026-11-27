import TcpLayerTopTimersTickReturnListenRel
import TcpLayerTopTimersTickReturnTwRel
import TcpLayerTopTimersTickRelOut
import TcpLayerTopHandshakeTickSpecs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopHandshakeSynRecvSettle
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnOut

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

include laws in
/-- A successful row tick preserves the host frame, including when a return to
LISTEN closes the selected slot because another listener overlaps. -/
theorem tick_frame_of_run {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickFrame mem s s' at_ := by
  rw [tick_row_for_take_spec mem s at_ now row row1 back hmut hrun] at htick
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hslot1 : SlotSome mem { s with rows := back (some row1) } at_ row1 :=
    (slot_cases hup hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩)
  by_cases hb : backToListen row.state row1.state = true
  · simp only [hb, ↓reduceIte] at htick
    by_cases hc : ListenConflict mem { s with rows := back (some row1) } at_
        row1.ends.local_port row1.bound
    · obtain ⟨rs, row2, _, hcl, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickRow.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row1
      obtain ⟨back2, hm2, hs2⟩ := settle_listen_close_spec laws _ at_ row1 row2 hslot1 hc hcl
      rw [hs2, bind_ok] at htick
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
      obtain ⟨hc2, hr2⟩ := laws.rows.2.1 _ at_ row1 back2 hm2 row2
      refine
        { clock := rfl, key_eq := rfl, turn := rfl, owed := rfl,
          owed_start := rfl, owed_len := rfl, deferred_mask := rfl, deferred_at := rfl,
          prepared := rfl, built := rfl, count := hc2.trans hup.count, other := ?_ }
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row2)) j = _
      rw [hr2 j]
      obtain ⟨_, hr1⟩ := laws.rows.2.1 s.rows at_ row back hmut row1
      simp only [hj, ↓reduceIte]
      rw [hr1 j]
      simp only [hj, ↓reduceIte]
    · rw [settle_listen_keep_spec laws _ at_ row1 hslot1 hc, bind_ok] at htick
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
      exact tickFrame_of_slotUpdate hup rfl rfl
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    exact tickFrame_of_slotUpdate hup rfl rfl

variable {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A synchronized SYN-RECEIVED row has a successful actual timer tick. -/
theorem syn_received_tick_exists {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hRel : TcpTopRel mem laws config key s l h) (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row) (hst : row.state = .SynReceived) :
    ∃ row1, output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1 := by
  obtain ⟨cs, _, hrows, hnb, hdue⟩ := hRel.witness
  have hi := TcpLayerTopTimersTickSlot.slotInv_of_invs
    hRel.clock_inv hRel.host_queue hrows hnb hdue hslot
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := hi.slot_wf
  obtain ⟨hiss, _, huna_next, hnext_max, hmax, _, _, _, _, _, _, _, _, _, _, _, hvalid, hbnd, _, _, _, _, _, _,
    _, hcg, _⟩ := hfr hft
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hi.row_now_le
  obtain ⟨row1, out, hr, _⟩ := TcpLayerTopHandshakeTickSpecs.tick_syn_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now (Or.inr hst) ((hi.syn_una_iss_sync hft).1 (Or.inr hst)) hle
    (hi.live_no_reset (by rw [hst]; intro h; cases h)) hi.cold_mask_sound hvalid hbnd hcg
    hiss (Nat.le_trans huna_next hnext_max) hmax (hi.time_wait_only (by rw [hst]; intro h; cases h)) hi.idle_deadlines_exact.1
  exact ⟨row1, (output_tick_bumped _ _ _ _ row now).trans hr⟩

/-- The row relation excludes an answered probe before the SYN is acknowledged. -/
theorem syn_probe_not_answered {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    (hRel : TcpTopRel mem laws config key s l h) (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state) (hsyn : row.send.una = row.send.iss) :
    ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) := by
  obtain ⟨cs, _, hrows, hnb, hdue⟩ := hRel.witness
  have hi := TcpLayerTopTimersTickSlot.slotInv_of_invs
    hRel.clock_inv hRel.host_queue hrows hnb hdue hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft4⟩ := hi.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hrm, _⟩ := hft4 hft
  intro hp
  rw [hrm.syn_probe_unanswered hft hsyn] at hp
  cases hp.2

theorem tick_row_out_return_listen_of_run_with_timing {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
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
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  have hp := fun hft hsyn => syn_probe_not_answered hRel hslot hft hsyn
  have hrun' : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TickRun
    simp only [hdue.1.2.1]
    exact hrun
  have hframe := tick_frame_of_run (laws := laws) hslot hmut hrun' htick
  obtain ⟨es, hr, ha, ho, _, _, hs, row', hslot', hc, hk, suffix, post⟩ :=
    TcpLayerTopTimersTickReturnListenRel.tick_return_listen_rel_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue retry htick hp
  refine ⟨?_, es, hr, ha, ho, suffix, post⟩
  refine ⟨es, hr, ha, ho, hframe, fun hn _ => (hn hdue.1.2.1).elim,
    row', hslot', hc, ?_⟩
  by_cases hclosed : closed = true
  · exact Or.inr (Or.inl (hc.mp hclosed))
  · have hf : closed = false := by cases closed <;> simp_all
    exact Or.inr (Or.inr ⟨hdue.1.1, Or.inl (by rw [hk hf]; exact hs)⟩)


theorem tick_row_out_return_listen_of_run_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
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
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _⟩ :=
    tick_row_out_return_listen_of_run_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther⟩

#print axioms tick_row_out_return_listen_of_run_with_timing


theorem tick_row_out_return_listen_of_run {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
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
    (hdue : ReturnListen row now)
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  exact (tick_row_out_return_listen_of_run_with_reads hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue (retry cs hR hRows) htick).1

#print axioms tick_row_out_return_listen_of_run_with_reads

theorem tick_row_out_return_tw_of_run_with_timing_records {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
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
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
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
          (∀ r, SlotSome mem s' at_ r → r.state = .Closed ∨ (r.state = .TimeWait ∧
            ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
              (cs' (slotRecordId at_ r)).getLast? =
                some (TcpLayerTopHandshakeSynRecvResumed.resumedNext prev inc))) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  have hp := fun hft hsyn => syn_probe_not_answered hRel hslot hft hsyn
  have hrun' : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TickRun
    simp only [hdue.1.2.1]
    exact hrun
  have hframe := tick_frame_of_run (laws := laws) hslot hmut hrun' htick
  obtain ⟨es, hr, ha, ho, _, _, hs, hslot', hc, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, lastLog, timing⟩ :=
    TcpLayerTopTimersTickReturnTwRel.tick_return_tw_rel_with_timing_records hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue htick retry hp
  refine ⟨?_, es, hr, ha, ho, suffix, postCs, postReads, postRows, postNb, postDue, sameOther,
    ?_, timing⟩
  rotate_left
  · intro r slot
    obtain ⟨_, _, _, atSlot⟩ := slot
    obtain ⟨_, _, _, atSlot1⟩ := id hslot'
    rw [atSlot1] at atSlot
    obtain rfl := Option.some.inj (ok_inj atSlot)
    rcases hs with ht | hcl
    · exact Or.inr ⟨ht, lastLog ht⟩
    · exact Or.inl hcl
  refine ⟨es, hr, ha, ho, hframe, fun hn _ => (hn hdue.1.2.1).elim,
    row1, hslot', hc, ?_⟩
  rcases hs with ht | hc
  · exact Or.inr (Or.inr ⟨hdue.1.1, Or.inr ht⟩)
  · exact Or.inr (Or.inl hc)

theorem tick_row_out_return_tw_of_run_with_timing {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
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
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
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
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _, timing⟩ :=
    tick_row_out_return_tw_of_run_with_timing_records hRel hR hRows hnb hdueBefore hnow hslot hmut
      hrun hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, timing⟩


theorem tick_row_out_return_tw_of_run_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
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
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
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
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _⟩ :=
    tick_row_out_return_tw_of_run_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther⟩

#print axioms tick_row_out_return_tw_of_run_with_timing_records
#print axioms tick_row_out_return_tw_of_run_with_timing


theorem tick_row_out_return_tw_of_run {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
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
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  exact (tick_row_out_return_tw_of_run_with_reads hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue (retry cs hR hRows) htick).1

#print axioms tick_row_out_return_tw_of_run_with_reads

theorem tick_row_out_return_listen_with_timing {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨o, back, hread, hmut⟩ := laws.rows.1 s.rows at_
  have hs := hslot
  obtain ⟨_, _, _, hslotread⟩ := hs
  rw [hslotread] at hread
  cases ok_inj hread
  obtain ⟨row1, hrun⟩ := syn_received_tick_exists hRel hnow hslot hdue.1.1
  exact tick_row_out_return_listen_of_run_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue retry htick


theorem tick_row_out_return_listen_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _⟩ :=
    tick_row_out_return_listen_with_timing hRel hR hRows hnb hdueBefore hnow hslot hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther⟩

#print axioms tick_row_out_return_listen_with_timing


theorem tick_row_out_return_listen {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnListen row now)
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  exact (tick_row_out_return_listen_with_reads hRel hR hRows hnb hdueBefore hnow hslot hdue (retry cs hR hRows) htick).1

#print axioms tick_row_out_return_listen_with_reads

theorem tick_row_out_return_tw_with_timing_records {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnTimeWait row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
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
          (∀ r, SlotSome mem s' at_ r → r.state = .Closed ∨ (r.state = .TimeWait ∧
            ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
              (cs' (slotRecordId at_ r)).getLast? =
                some (TcpLayerTopHandshakeSynRecvResumed.resumedNext prev inc))) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨o, back, hread, hmut⟩ := laws.rows.1 s.rows at_
  have hs := hslot
  obtain ⟨_, _, _, hslotread⟩ := hs
  rw [hslotread] at hread
  cases ok_inj hread
  obtain ⟨row1, hrun⟩ := syn_received_tick_exists hRel hnow hslot hdue.1.1
  exact tick_row_out_return_tw_of_run_with_timing_records hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue retry htick

theorem tick_row_out_return_tw_with_timing {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnTimeWait row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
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
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _, timing⟩ :=
    tick_row_out_return_tw_with_timing_records hRel hR hRows hnb hdueBefore hnow hslot hdue retry
      htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, timing⟩


theorem tick_row_out_return_tw_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnTimeWait row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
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
  obtain ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther, _⟩ :=
    tick_row_out_return_tw_with_timing hRel hR hRows hnb hdueBefore hnow hslot hdue retry htick
  exact ⟨out, es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb,
    postDue, sameOther⟩

#print axioms tick_row_out_return_tw_with_timing_records
#print axioms tick_row_out_return_tw_with_timing


theorem tick_row_out_return_tw {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : ReturnTimeWait row now)
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  exact (tick_row_out_return_tw_with_reads hRel hR hRows hnb hdueBefore hnow hslot hdue (retry cs hR hRows) htick).1

#print axioms tick_row_out_return_tw_with_reads

end TcpLayerTopTimersTickReturnOut

#print axioms TcpLayerTopTimersTickReturnOut.tick_frame_of_run
#print axioms TcpLayerTopTimersTickReturnOut.syn_probe_not_answered
#print axioms TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen
#print axioms TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw
#print axioms TcpLayerTopTimersTickReturnOut.syn_received_tick_exists
#print axioms TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_of_run
#print axioms TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_of_run
