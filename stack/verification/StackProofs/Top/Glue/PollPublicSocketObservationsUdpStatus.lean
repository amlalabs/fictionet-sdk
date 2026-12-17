import StackProofs.Top.Glue.PollPublicSocketObservationsUdpLookup

/-! # The native results of the UDP `options` and `status` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A run of contiguous entries ends where its octets do. -/
private theorem contig_sum : ∀ (a : Nat × Nat) (rs : List (Nat × Nat)), UdpRing.Contig (a :: rs) →
    a.1 + ((a :: rs).map (·.2)).sum = UdpRing.lastEnd (a :: rs)
  | a, [], _ => by simp [UdpRing.lastEnd]
  | a, b :: rest, h => by
    have next := contig_sum b rest h.2
    have start := h.1
    simp only [List.map_cons, List.sum_cons] at next ⊢
    rw [UdpRing.lastEnd_cons]
    omega

/-- The octets of the live runs fit twice in the ring. -/
private theorem layout_sum {cap t : Nat} {rs : List (Nat × Nat)} (h : UdpRing.Layout cap t rs) :
    (rs.map (·.2)).sum ≤ cap + cap := by
  cases rs with
  | nil => simp
  | cons r rest =>
    obtain ⟨u, w, parts⟩ := h
    obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil parts.nonempty
    have first := contig_sum a us parts.contig
    have fits := parts.fits
    have head : a = r := by
      have := parts.split
      simp only [List.cons_append, List.cons.injEq] at this
      exact this.1.symm
    have last : (w.map (·.2)).sum ≤ cap := by
      rcases parts.tail with none_ | ⟨x, w', wrapped⟩
      · simp [none_.empty]
      · have sum := contig_sum x w' (wrapped.cons ▸ wrapped.contig)
        have before := wrapped.before_first
        have tail := wrapped.tail
        rw [wrapped.cons] at tail ⊢
        rw [← head] at before
        omega
    rw [parts.split, List.map_append, List.sum_append]
    omega

/-- `Queue.octets` adds the stored lengths of every entry. -/
private theorem observed_queue_octets {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : View refM refP q es met pay) :
    ∃ total, Queue.octets refM mutM refP mutP q = ok total ∧ total.val = (es.map (·.len.val)).sum := by
  have entries : (Slice.len met).val = met.length := UdpLayerRfc.slice_len_val met
  have bound : (es.map (·.len.val)).sum ≤ Usize.max := by
    have := layout_sum view.layout
    have twice := view.fitsP
    simp only [List.map_map] at this
    exact (show (es.map (·.len.val)).sum ≤ _ from this).trans twice
  have loop : ∀ (n : Nat) (seen total : Usize), seen.val + n = es.length →
      total.val + ((es.drop seen.val).map (·.len.val)).sum = (es.map (·.len.val)).sum →
      ∃ out, Queue.octets_loop refM q.meta q.start q.len (Slice.len met) total seen = ok out ∧
        out.val = (es.map (·.len.val)).sum := by
    intro n
    induction n with
    | zero =>
      intro seen total done sum
      refine ⟨total, ?_, ?_⟩
      · rw [Queue.octets_loop]
        have : ¬ seen < q.len := by
          change ¬ seen.val < q.len.val
          rw [view.len]; omega
        simp [this]
      · rw [List.drop_eq_nil_of_le (by omega)] at sum
        simpa using sum
    | succ n ih =>
      intro seen total left sum
      have inside : seen.val < es.length := by omega
      have more : seen < q.len := by
        change seen.val < q.len.val
        rw [view.len]; exact inside
      have room := view.room
      have start := view.start
      have fitsM := view.fitsM
      have len := view.len
      obtain ⟨i, iEq, iVal⟩ := Library.ok_of_spec (Usize.add_spec (x := q.start) (y := seen) (by scalar_tac))
      obtain ⟨slot, slotEq, slotVal⟩ := UdpLayerRfc.wrap_slot_spec i (Slice.len met) (by rw [entries]; exact view.entries)
      rw [entries, iVal] at slotVal
      have within : slot.val < met.length := by rw [slotVal]; exact Nat.mod_lt _ view.entries
      obtain ⟨m, mEq, mVal⟩ := Library.ok_of_spec (Slice.index_usize_spec met slot within)
      have same : m = es[seen.val] := by
        have at_ := view.slots seen.val inside
        rw [← slotVal, List.getElem?_eq_getElem within, Option.some.injEq] at at_
        rw [mVal, ← at_]
      have split : ((es.drop seen.val).map (·.len.val)).sum =
          m.len.val + ((es.drop (seen.val + 1)).map (·.len.val)).sum := by
        rw [List.drop_eq_getElem_cons inside, List.map_cons, List.sum_cons, same]
      obtain ⟨total', totalEq, totalVal⟩ := Library.ok_of_spec
        (Usize.add_spec (x := total) (y := m.len) (by omega))
      obtain ⟨seen', seenEq, seenVal⟩ := Library.ok_of_spec
        (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
      have one : seen'.val = seen.val + 1 := by rw [seenVal]; rfl
      obtain ⟨out, run, value⟩ := ih seen' total' (by omega) (by rw [one]; omega)
      refine ⟨out, ?_, value⟩
      rw [Queue.octets_loop]
      simp only [more, ↓reduceIte, view.hmeta, iEq, slotEq, mEq, totalEq, seenEq, Std.bind_ok]
      exact run
  obtain ⟨out, run, value⟩ := loop es.length 0#usize 0#usize (by simp) (by simp)
  exact ⟨out, by unfold Queue.octets; simp only [view.hmeta, Std.bind_ok]; exact run, value⟩

/-- `options` returns for every handle. It needs nothing of the rows. -/
theorem udpSockets_options_returns
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (table : UdpSocks) (handle : sockets.UdpHandle) :
    ∃ answer, sockets.udp_calls.UdpSockets.options udp table handle = ok answer ∧
      UdpOptionsObserved udp table handle answer := by
  obtain ⟨entries, read, ⟨refused, _⟩ | ⟨slot, entry, selected, place, entryAt, tag⟩⟩ :=
    udpSockets_lookup entriesLaw table handle
  · refine ⟨.Err (), ?_, .stale refused⟩
    unfold sockets.udp_calls.UdpSockets.options
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry) entries slot =
        ok (some entry) := by rw [← entryAt]; rfl
    refine ⟨_, ?_, .settings slot entries entry selected read entryAt tag⟩
    unfold sockets.udp_calls.UdpSockets.options
    simp only [selected, core.result.Result.Insts.CoreOpsTry.branch, read, get, Std.bind_ok]

theorem UdpOptionsObserved.of_run
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {table : UdpSocks} {handle : sockets.UdpHandle} {answer}
    (ran : sockets.udp_calls.UdpSockets.options udp table handle = ok answer) :
    UdpOptionsObserved udp table handle answer := by
  obtain ⟨_, returned, read⟩ := udpSockets_options_returns entriesLaw table handle
  obtain rfl := Library.ok_inj (returned.symm.trans ran)
  exact read

/-- `status` returns for every handle. -/
theorem udpSockets_status_returns
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {table : UdpSocks}
    (queues : UdpQueuesRead udp table) (handle : sockets.UdpHandle) :
    ∃ answer, sockets.udp_calls.UdpSockets.status udp table handle = ok answer ∧
      UdpStatusObserved udp table handle answer := by
  obtain ⟨entries, read, ⟨refused, _⟩ | ⟨slot, entry, selected, place, entryAt, tag⟩⟩ :=
    udpSockets_lookup entriesLaw table handle
  · refine ⟨.Err (), ?_, .stale refused⟩
    unfold sockets.udp_calls.UdpSockets.status
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · obtain ⟨found, _, rowAt, _⟩ := storage.rows.1 table.udp.rows slot
    cases found with
    | none =>
      refine ⟨_, ?_, .missing slot selected rowAt⟩
      unfold sockets.udp_calls.UdpSockets.status sockets.udp_calls.UdpSockets.status_at
      simp only [selected, core.result.Result.Insts.CoreOpsTry.branch, rowAt, Std.bind_ok,
        sockets.ListenEndpoint.Insts.CoreDefaultDefault.default]
    | some row =>
      obtain ⟨⟨held, metas, octets, rx, _⟩, sent, metas', octets', tx⟩ := queues slot row rowAt
      obtain ⟨recvQueue, recvRun, recvCount⟩ := observed_queue_octets
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) rx
      obtain ⟨sendQueue, sendRun, sendCount⟩ := observed_queue_octets
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) tx
      refine ⟨_, ?_, .socket slot entry row held sent metas metas' octets octets' sendQueue recvQueue
        ⟨selected, place, ⟨entries, read, entryAt⟩, tag, rowAt⟩ rx tx recvCount sendCount⟩
      unfold sockets.udp_calls.UdpSockets.status sockets.udp_calls.UdpSockets.status_at
      simp only [selected, core.result.Result.Insts.CoreOpsTry.branch, rowAt, recvRun, sendRun, Std.bind_ok]

theorem UdpStatusObserved.of_run
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {table : UdpSocks}
    (queues : UdpQueuesRead udp table) {handle : sockets.UdpHandle} {answer}
    (ran : sockets.udp_calls.UdpSockets.status udp table handle = ok answer) :
    UdpStatusObserved udp table handle answer := by
  obtain ⟨_, returned, read⟩ := udpSockets_status_returns entriesLaw storage queues handle
  obtain rfl := Library.ok_inj (returned.symm.trans ran)
  exact read

/-- `can_recv` is true exactly when a `peek` on the same table gives a datagram. -/
theorem UdpStatusObserved.can_recv_iff {table : UdpSocks} {handle : sockets.UdpHandle}
    {status : sockets.udp.UdpStatus} {answer}
    (observed : UdpStatusObserved udp table handle (.Ok status)) (peek : UdpPeekRead udp table handle answer) :
    status.can_recv = true ↔ ∃ data peer, answer = .Ok (data, peer) := by
  cases observed with
  | missing slot selected noRow =>
    cases peek with
    | stale | missing | empty => simp
    | datagram slot' entry row m rest metas octets data at_ held kind value length =>
      cases core.result.Result.Ok.inj (Library.ok_inj (selected.symm.trans at_.selected))
      cases Library.ok_inj (noRow.symm.trans at_.rowAt)
  | socket slot entry row held sent metas metas' octets octets' sendQueue recvQueue at_ rx tx recvCount sendCount =>
    simp only [decide_eq_true_eq]
    cases peek with
    | stale refused => cases Library.ok_inj (refused.symm.trans at_.selected)
    | missing slot' selected noRow =>
      cases core.result.Result.Ok.inj (Library.ok_inj (selected.symm.trans at_.selected))
      cases Library.ok_inj (noRow.symm.trans at_.rowAt)
    | empty slot' entry' row' at' nothing =>
      cases core.result.Result.Ok.inj (Library.ok_inj (at'.selected.symm.trans at_.selected))
      cases Library.ok_inj (at'.rowAt.symm.trans at_.rowAt)
      simp [nothing]
    | datagram slot' entry' row' m rest metas' octets' data at' held' kind value length =>
      cases core.result.Result.Ok.inj (Library.ok_inj (at'.selected.symm.trans at_.selected))
      cases Library.ok_inj (at'.rowAt.symm.trans at_.rowAt)
      refine ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ?_⟩
      change 0 < row.rx.len.val
      rw [held'.len]
      simp

/-- `recv_queue` is at least the length of the datagram `peek` gives. It can be
more: IP options and later datagrams count too. -/
theorem UdpStatusObserved.peek_le {table : UdpSocks} {handle : sockets.UdpHandle}
    {status : sockets.udp.UdpStatus} {data : Slice U8} {peer}
    (observed : UdpStatusObserved udp table handle (.Ok status))
    (peek : UdpPeekRead udp table handle (.Ok (data, peer))) :
    data.length ≤ status.recv_queue.val := by
  cases peek with
  | datagram slot' entry' row' m rest metas' octets' data at' held' kind value length =>
    cases observed with
    | missing slot selected noRow =>
      cases core.result.Result.Ok.inj (Library.ok_inj (selected.symm.trans at'.selected))
      cases Library.ok_inj (noRow.symm.trans at'.rowAt)
    | socket slot entry row held sent metas metas' octets octets' sendQueue recvQueue at_ rx tx recvCount sendCount =>
      cases core.result.Result.Ok.inj (Library.ok_inj (at'.selected.symm.trans at_.selected))
      cases Library.ok_inj (at'.rowAt.symm.trans at_.rowAt)
      obtain ⟨_, run, total⟩ := observed_queue_octets
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) held'
      obtain ⟨_, run', total'⟩ := observed_queue_octets
        (mutM := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
        (mutP := udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst) rx
      cases Library.ok_inj (run.symm.trans run')
      change data.length ≤ recvQueue.val
      rw [recvCount, ← total', total, List.map_cons, List.sum_cons]
      omega

end StackGlue.Poll
