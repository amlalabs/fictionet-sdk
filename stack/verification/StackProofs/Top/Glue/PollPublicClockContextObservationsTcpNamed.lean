import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpCalls

/-! # Naming and giving up a TCP socket keeps the TCP table ready

`add_tcp` tags one free entry and counts it. `remove_tcp` and `release_tcp`
clear one tag, count one less, and mark the layer pending, so the table asks
the TCP host for its deadline until a poll has settled it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Writing one entry moves the number of tags by that entry's tag. -/
theorem tcpTagged_set (es : List sockets.TcpEntry) {i : Nat} (lt : i < es.length) (e : sockets.TcpEntry) :
    tcpTagged (es.set i e) + (if (es[i]).tag = 0#u64 then 0 else 1) =
      tcpTagged es + (if e.tag = 0#u64 then 0 else 1) := by
  unfold tcpTagged
  rw [List.countP_set lt]
  have le : (if decide ((es[i]).tag ≠ 0#u64) = true then 1 else 0) ≤
      es.countP fun e => decide (e.tag ≠ 0#u64) := by
    split
    · rename_i h
      exact List.countP_pos_iff.mpr ⟨_, List.getElem_mem lt, h⟩
    · exact Nat.zero_le _
  by_cases old : (es[i]).tag = 0#u64 <;> by_cases new : e.tag = 0#u64 <;>
    simp only [old, new, ne_eq, not_true_eq_false, not_false_eq_true, decide_false, decide_true, Bool.false_eq_true,
      ↓reduceIte] at le ⊢ <;> omega

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- The count and the entries read against each other, as `add` carries them. -/
private def Counted (tcp : sockets.TcpMemory TM TE B G C O) (t : TE) (count : Usize) : Prop :=
  ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref t = ok es ∧ count.val = tcpTagged es.val ∧
    ∀ (i : Usize) e, es[i]? = some e → e.state ≠ .Named → e.tag = 0#u64

private theorem counted_write {t : TE} {count count' : Usize} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {slot : Usize} {old new : sockets.TcpEntry}
    (counted : Counted tcp t count)
    (borrowed : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut t = ok (es, back))
    (at_ : es[slot]? = some old) (unnamed : new.state ≠ .Named → new.tag = 0#u64)
    (moves : count'.val + (if old.tag = 0#u64 then 0 else 1) = count.val + (if new.tag = 0#u64 then 0 else 1)) :
    Counted tcp (back (es.set_opt slot (some new))) count' := by
  obtain ⟨es0, read0, counts, others⟩ := counted
  obtain ⟨esRef, back0, readRef, borrowed0, view⟩ := tcpEntries t
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans borrowed))
  obtain rfl := Library.ok_inj (readRef.symm.trans read0)
  obtain ⟨lt, oldEq⟩ := List.getElem?_eq_some_iff.mp at_
  refine ⟨_, view _ (by simp [Slice.length]), ?_, fun i e h other => ?_⟩
  · have moved := tcpTagged_set esRef.val lt new
    rw [oldEq] at moved
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    omega
  · by_cases eq : i = slot
    · subst eq
      rw [slice_set_opt_some_getElem?_self esRef i new lt] at h
      cases Option.some.inj h
      exact unnamed other
    · rw [slice_set_opt_some_getElem?_ne esRef slot i new (Ne.symm eq)] at h
      exact others i e h other

omit tcpEntries in
private theorem get_mut_entry (es : Slice sockets.TcpEntry) (slot : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot =
      ok (es[slot]?, fun y => es.set_opt slot y) := by
  unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl

private theorem counted_give_back {t : TE} {count : Usize} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {slot : Usize} (counted : Counted tcp t count)
    (borrowed : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut t = ok (es, back)) :
    Counted tcp (back (es.set_opt slot es[slot]?)) count := by
  cases at_ : es[slot]? with
  | some old =>
    refine counted_write tcpEntries counted borrowed at_ (fun other => ?_) rfl
    obtain ⟨es0, read0, _, others⟩ := counted
    obtain ⟨esRef, back0, readRef, borrowed0, _⟩ := tcpEntries t
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans borrowed))
    obtain rfl := Library.ok_inj (readRef.symm.trans read0)
    exact others slot old at_ other
  | none =>
    obtain ⟨es0, read0, counts, others⟩ := counted
    obtain ⟨esRef, back0, readRef, borrowed0, view⟩ := tcpEntries t
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans borrowed))
    obtain rfl := Library.ok_inj (readRef.symm.trans read0)
    have same : (esRef.set_opt slot none).val = esRef.val := by rw [Slice.set_opt_val_eq, list_set_opt_none]
    refine ⟨_, view _ (by simp [Slice.length]), by rw [same]; exact counts, fun i e h => ?_⟩
    rw [slice_set_opt_none_getElem?] at h
    exact others i e h

private theorem add_loop_counted (set : U32) (rows : Usize) : ∀ (t : TE) (count index : Usize) res,
    sockets.tcp.TcpSockets.add_loop tcp t count set rows index = ok res → Counted tcp t count →
    Counted tcp res.2.1 res.2.2 ∧ count.val ≤ res.2.2.val := by
  intro t count index
  generalize distance : rows.val - index.val = n
  induction n using Nat.strong_induction_on generalizing t count index with
  | _ n ih =>
  subst n
  intro res run counted
  rw [sockets.tcp.TcpSockets.add_loop.eq_def] at run
  by_cases inRange : index < rows
  · rw [ite_eq_left inRange] at run
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index rows inRange
    have less : rows.val - next.val < rows.val - index.val := by
      change index.val < rows.val at inRange
      omega
    obtain ⟨⟨es, back⟩, borrowed, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    rw [get_mut_entry, Std.bind_ok] at run
    simp only [uncurry_apply_pair] at run
    have given := counted_give_back tcpEntries (slot := index) counted borrowed
    cases at_ : es[index]? with
    | none =>
      rw [at_] at run given
      dsimp only at run
      rw [added, Std.bind_ok] at run
      exact ih _ less _ count next rfl res run given
    | some e =>
      rw [at_] at run given
      dsimp only at run
      obtain ⟨free, isFree, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i free
        subst free
        have state : e.state = .Free := by cases h : e.state <;> simp [h] at isFree ⊢
        split at run
        · obtain ⟨generation, grown, run⟩ := Library.bind_ok_inv run
          obtain ⟨tag, tagged, run⟩ := Library.bind_ok_inv run
          obtain ⟨count', counts, run⟩ := Library.bind_ok_inv run
          obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
          have tagNe : tag ≠ 0#u64 := tag_of_ne_zero tagged (by
            have := Library.add_val grown
            intro zero
            rw [zero] at this
            have one : (1#u32 : U32).val = 1 := rfl
            have none : (0#u32 : U32).val = 0 := rfl
            omega)
          have countVal : count'.val = count.val + 1 := Library.add_val counts
          have oldTag : e.tag = 0#u64 := by
            obtain ⟨es0, read0, _, others⟩ := counted
            obtain ⟨esRef, back0, readRef, borrowed0, _⟩ := tcpEntries t
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans borrowed))
            obtain rfl := Library.ok_inj (readRef.symm.trans read0)
            exact others index e at_ (by rw [state]; exact nofun)
          have wrote := counted_write tcpEntries counted borrowed at_
            (new := { sockets.TcpEntry.EMPTY with tag, generation, state := .Named }) (count' := count')
            (fun other => (other rfl).elim) (by simp [oldTag, tagNe, countVal])
          cases row with
          | none =>
            dsimp only at run
            rw [added, Std.bind_ok] at run
            obtain ⟨last, le⟩ := ih _ less _ count' next rfl res run wrote
            exact ⟨last, by omega⟩
          | some row => cases Library.ok_inj run; exact ⟨wrote, by dsimp only; omega⟩
        · rw [added, Std.bind_ok] at run
          exact ih _ less _ count next rfl res run given
      · rw [added, Std.bind_ok] at run
        exact ih _ less _ count next rfl res run given
  · rw [ite_eq_right inRange] at run
    cases Library.ok_inj run
    exact ⟨counted, le_refl _⟩

/-- `add_tcp` keeps the TCP table ready, full or not. -/
theorem TcpTableReady.add_tcp {ss after : Socks} {answer} (ready : TcpTableReady tcp ss.tcp)
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (answer, after)) : TcpTableReady tcp after.tcp := by
  unfold sockets.SocketSet.add_tcp at run
  obtain ⟨⟨_, ts⟩, add, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  unfold sockets.tcp.TcpSockets.add at add
  obtain ⟨rows, _, add⟩ := Library.bind_ok_inv add
  obtain ⟨⟨_, t, count⟩, loop, add⟩ := Library.bind_ok_inv add
  cases (Library.ok_pair_inj add).2
  obtain ⟨counted, le⟩ := add_loop_counted tcpEntries _ rows _ _ _ _ loop ready.entries.read
  refine ⟨⟨counted⟩, fun none quiet => ready.resting (UScalar.eq_of_val_eq ?_) quiet⟩
  have : count.val = 0 := congrArg UScalar.val none
  dsimp only at le
  change ss.tcp.count.val = 0
  omega

private theorem leave_ready {ts after : TcpSocks} {slot : Usize} {e : sockets.TcpEntry} {es : Slice sockets.TcpEntry}
    (counted : TcpEntriesCounted tcp ts)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es)
    (at_ : es[slot]? = some e) (tag : e.tag ≠ 0#u64)
    (run : sockets.tcp.TcpSockets.leave tcp ts slot = ok after) :
    TcpEntriesCounted tcp after ∧ after.pending = true := by
  unfold sockets.tcp.TcpSockets.leave at run
  obtain ⟨⟨es', back⟩, borrowed, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  rw [get_mut_entry, Std.bind_ok] at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨esRef, back0, readRef, borrowed0, _⟩ := tcpEntries ts.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans borrowed))
  obtain rfl := Library.ok_inj (readRef.symm.trans read)
  rw [at_] at run
  simp only [lift, Std.bind_ok, sockets.tcp.TcpSockets.mark_input] at run
  cases Library.ok_inj run
  refine ⟨⟨?_⟩, rfl⟩
  have pos : 0 < ts.count.val := by
    obtain ⟨es0, read0, counts, _⟩ := counted.read
    obtain rfl := Library.ok_inj (read0.symm.trans read)
    rw [counts]
    exact List.countP_pos_iff.mpr ⟨e, List.mem_of_getElem? at_, by simpa only [decide_eq_true_eq] using tag⟩
  have less : (core.num.Usize.saturating_sub ts.count 1#usize).val = ts.count.val - 1 := by
    have := Library.usize_saturating_sub_val ts.count 1#usize
    simpa using this
  exact counted_write tcpEntries counted.read borrowed at_ (fun _ => rfl) (by
    simp only [tag, ↓reduceIte]
    omega)

variable (tcpRows : RowsLawful
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
include tcpRows

private theorem free_if_settled_ready {ts after : TcpSocks} {slot : Usize} (counted : TcpEntriesCounted tcp ts)
    (zero : ∀ es e, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
      es[slot]? = some e → e.tag = 0#u64)
    (pending : ts.pending = true) (run : sockets.tcp.TcpSockets.free_if_settled tcp ts slot = ok after) :
    TcpEntriesCounted tcp after ∧ after.pending = true := by
  unfold sockets.tcp.TcpSockets.free_if_settled at run
  obtain ⟨⟨_, mid⟩, pull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, count, same⟩ := tcpSockets_pull_reports_metaEq tcpEntries pull
  obtain ⟨_, _, _, _, _, _, _, kept, _⟩ := tcp_pull_reports_rows tcpRows (.refl _ ts.host.rows) pull
  have midCounted : TcpEntriesCounted tcp mid := counted.keep count (.of_meta same)
  obtain ⟨⟨settled, host⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases settled with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨⟨midCounted.read⟩, kept.trans pending⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨es, back⟩, borrowed, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    rw [get_mut_entry, Std.bind_ok] at run
    simp only [uncurry_apply_pair] at run
    cases at_ : es[slot]? with
    | none =>
      have given := counted_give_back tcpEntries (slot := slot) midCounted.read borrowed
      rw [at_] at run given
      cases Library.ok_inj run
      exact ⟨⟨given⟩, kept.trans pending⟩
    | some e =>
      rw [at_] at run
      cases Library.ok_inj run
      have tag : e.tag = 0#u64 := by
        obtain ⟨es0, read0, _, _⟩ := counted.read
        obtain ⟨es1, read1, length, tags⟩ := same es0 read0
        obtain ⟨esRef, back0, readRef, borrowed0, _⟩ := tcpEntries mid.entries
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans borrowed))
        obtain rfl := Library.ok_inj (readRef.symm.trans read1)
        have lt : slot.val < es0.val.length := by
          have : slot.val < esRef.val.length := (List.getElem?_eq_some_iff.mp at_).1
          have : esRef.val.length = es0.val.length := length
          omega
        have old : es0[slot]? = some (es0.val[slot.val]'lt) := by
          rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem lt
        exact (tags slot _ e old at_).2.1.trans (zero es0 _ read0 old)
      exact ⟨⟨counted_write tcpEntries midCounted.read borrowed at_ (new := { e with state := .Free })
        (fun _ => tag) rfl⟩, kept.trans pending⟩

omit tcpRows in
private theorem leave_slot_zero {ts after : TcpSocks} {slot : Usize}
    (run : sockets.tcp.TcpSockets.leave tcp ts slot = ok after) {es0 : Slice sockets.TcpEntry}
    (read0 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es0) :
    ∀ es e, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok es →
      es[slot]? = some e → e.tag = 0#u64 := by
  intro es e read at_
  obtain ⟨_, _, spec⟩ := tcpSockets_leave_slot_spec tcpEntries run
  obtain ⟨es', read', length, here, _⟩ := spec es0 read0
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  have lt : slot.val < es0.val.length := by
    have : slot.val < es'.val.length := (List.getElem?_eq_some_iff.mp at_).1
    have : es'.val.length = es0.val.length := length
    omega
  obtain ⟨e', at', tag, _⟩ := here (es0.val[slot.val]'lt) (by
    rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem lt)
  cases Option.some.inj (at_.symm.trans at')
  exact tag

private theorem remove_ready {ts after : TcpSocks} {slot : Usize} {e : sockets.TcpEntry} {es : Slice sockets.TcpEntry}
    (counted : TcpEntriesCounted tcp ts)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es)
    (at_ : es[slot]? = some e) (tag : e.tag ≠ 0#u64)
    (run : sockets.tcp.TcpSockets.remove tcp ts slot = ok after) :
    TcpEntriesCounted tcp after ∧ after.pending = true := by
  unfold sockets.tcp.TcpSockets.remove at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨host, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨called, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, left, run⟩ := Library.bind_ok_inv run
  have start : TcpEntriesCounted tcp { ts with host, called } := ⟨counted.read⟩
  obtain ⟨midCounted, pending⟩ := leave_ready tcpEntries start read at_ tag left
  exact free_if_settled_ready tcpEntries tcpRows midCounted (leave_slot_zero tcpEntries left read) pending run

omit tcpEntries tcpRows in
private theorem ready_of_pending {ts : TcpSocks} (kept : TcpEntriesCounted tcp ts ∧ ts.pending = true) :
    TcpTableReady tcp ts :=
  ⟨kept.1, fun _ quiet => by rw [kept.2] at quiet; cases quiet⟩

/-- `remove_tcp` with a tagged handle keeps the TCP table ready. -/
theorem TcpTableReady.remove_tcp {ss after : Socks} {handle : sockets.TcpHandle} {answer}
    (ready : TcpTableReady tcp ss.tcp) (tag : handle.tag ≠ 0#u64)
    (run : sockets.SocketSet.remove_tcp tcp udp ss handle = ok (answer, after)) : TcpTableReady tcp after.tcp := by
  unfold sockets.SocketSet.remove_tcp at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run
    exact ready
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨ts, removed, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    obtain ⟨es, e, read, _, at_, eq⟩ := tcpSockets_row_of_ok_iff.1 row
    exact ready_of_pending
      (remove_ready tcpEntries tcpRows ready.entries read at_ (by rw [eq]; exact tag) removed)

/-- `release_tcp` with a tagged handle keeps the TCP table ready. -/
theorem TcpTableReady.release_tcp {ss after : Socks} {handle : sockets.TcpHandle} {answer}
    (ready : TcpTableReady tcp ss.tcp) (tag : handle.tag ≠ 0#u64)
    (run : sockets.SocketSet.release_tcp tcp udp ss handle = ok (answer, after)) : TcpTableReady tcp after.tcp := by
  unfold sockets.SocketSet.release_tcp at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run
    exact ready
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨ts, released, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    obtain ⟨es, e, read, _, at_, eq⟩ := tcpSockets_row_of_ok_iff.1 row
    have tag : e.tag ≠ 0#u64 := by rw [eq]; exact tag
    refine ready_of_pending ?_
    unfold sockets.tcp.TcpSockets.release at released
    obtain ⟨o, _, released⟩ := Library.bind_ok_inv released
    obtain ⟨⟨mid, done⟩, called, released⟩ := Library.bind_ok_inv released
    simp only [uncurry_apply_pair] at released
    have same : mid.entries = ss.tcp.entries ∧ mid.count = ss.tcp.count := by
      cases o with
      | none => cases (Library.ok_pair_inj called).1; exact ⟨rfl, rfl⟩
      | some nm =>
        obtain ⟨⟨_, _⟩, _, called⟩ := Library.bind_ok_inv called
        simp only [uncurry_apply_pair] at called
        obtain ⟨_, _, called⟩ := Library.bind_ok_inv called
        cases (Library.ok_pair_inj called).1; exact ⟨rfl, rfl⟩
    have counted : TcpEntriesCounted tcp mid := ⟨by rw [same.1, same.2]; exact ready.entries.read⟩
    have read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref mid.entries = ok es := by rw [same.1]; exact read
    split at released
    · exact leave_ready tcpEntries (ts := { mid with called := true }) ⟨counted.read⟩ read at_ tag released
    · exact remove_ready tcpEntries tcpRows counted read at_ tag released

end

#print axioms TcpTableReady.add_tcp
#print axioms TcpTableReady.remove_tcp
#print axioms TcpTableReady.release_tcp

end StackGlue.Poll
