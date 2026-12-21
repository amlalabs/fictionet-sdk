import StackProofs.Top.Glue.PollActiveUdpSocketSendRoom

/-! # Replacing and invalidating native UDP send reservations -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "refM" udp => memory.Memory.coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp)
local notation "mutM" udp => memory.Memory.coreconvertAsMutSelf_MetaSliceMetaInst (udpMemOf udp)
local notation "refP" udp => memory.Memory.coreconvertAsRefSelf_PayloadSliceU8Inst (udpMemOf udp)
local notation "mutP" udp => memory.Memory.coreconvertAsMutSelf_PayloadSliceU8Inst (udpMemOf udp)

/-- A second successful native `send_room` installs the new reservation on the
same slot, preserves the live datagrams from before either call, and supplies
the receipt used to commit the new bytes. -/
theorem udpSockets_second_send_room_replaces_pending
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (laws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before staged : UdpSocks} {h : sockets.UdpHandle} {firstLen len : Usize}
    {firstTo to_ : sockets.udp.UdpTo} {firstBytes room written : Slice U8}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    (first : UdpPendingRoomReceipt udp before staged h firstLen firstTo firstBytes)
    (inv : UdpSocketTableInv udp staged) (hNz : h.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (run : sockets.udp_calls.UdpSockets.send_room udp staged st h len to_ = ok (.Ok room, back))
    (writtenLen : written.length = len.val) :
    UdpSocketTableInv udp (back (.Ok written)) ∧
    ∃ second : UdpPendingRoomReceipt udp staged (back (.Ok written)) h len to_ written,
      second.slot = first.slot ∧ second.row = { first.row with tx := first.tx' } ∧
      second.es = first.es ∧ second.met = first.met ∧ second.pay = first.pay' ∧
      (∀ m ∈ first.es, octetsOf second.pay'.val m = octetsOf first.pay.val m) ∧
      (∀ j, j ≠ first.slot → (udpRowsOf udp).row (back (.Ok written)).udp.rows j =
        (udpRowsOf udp).row before.udp.rows j) ∧
      (∀ c q n tagged, RetainedTableAccepted (udpMemOf udp) c q n staged.udp tagged →
        RetainedTableAccepted (udpMemOf udp) c q n (back (.Ok written)).udp tagged) := by
  obtain ⟨inv', _, _, _, outcome⟩ :=
    udpSockets_send_room_retained_outcome laws entriesLaw inv hNz run (.Ok written)
  obtain ⟨⟨second⟩, accepted⟩ := outcome first.slot _ _ _ _ first.rowOfAfter
    first.rowAfter first.viewAfter written (.inl ⟨rfl, writtenLen⟩)
  have slotEq : second.slot = first.slot :=
    core.result.Result.Ok.inj (Library.ok_inj (second.rowOf.symm.trans first.rowOfAfter))
  have rowEq : second.row = { first.row with tx := first.tx' } := by
    have read := second.rowBefore
    rw [slotEq, first.rowAfter] at read
    exact (Option.some.inj (Library.ok_inj read)).symm
  have view := second.viewBefore
  rw [rowEq] at view
  obtain ⟨esEq, metEq, payEq⟩ := view_det view first.viewAfter
  refine ⟨inv', second, slotEq, rowEq, esEq, metEq, payEq, ?_, ?_, accepted⟩
  · intro m hm
    have live := second.keepsLive m (esEq.symm ▸ hm)
    rw [payEq] at live
    exact live.trans (first.keepsLive m hm)
  · intro j hj
    exact (second.otherRows j (slotEq.symm ▸ hj)).trans (first.otherRows j hj)

/-- For a current, non-sentinel reservation on a live row, the translated
commit returns `InvalidCount` exactly when its actual placement check misses.
The rejection clears the pending record and leaves all reached UDP rows intact. -/
theorem udpSockets_send_written_invalidCount_iff_placement_mismatch
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (laws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us : UdpSocks} {h : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {es : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {nextPlace : Option Usize}
    (rowOf : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot))
    (read : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
    (entryRef : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es)
    (entryAt : es[slot]? = some entry)
    (active : entry.pending.len ≠ core.num.Usize.MAX)
    (place : Queue.place (refM udp) (mutM udp) (refP udp) (mutP udp) row.tx entry.pending.len =
      ok nextPlace) :
    (∃ after, sockets.udp_calls.UdpSockets.send_written udp us h =
      ok (.Err .InvalidCount, after) ∧ UdpRowsExtEq (udpMemOf udp) us.udp after.udp ∧
      ∃ es' entry', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok es' ∧
        es'[slot]? = some entry' ∧ entry' = { entry with pending := sockets.udp.Pending.NONE }) ↔
    nextPlace ≠ some entry.pending.place := by
  obtain ⟨es0, entryBack, ref0, mut0, viewBack⟩ := entriesLaw us.entries
  obtain rfl := Library.ok_inj (entryRef.symm.trans ref0)
  let cleared := { entry with pending := sockets.udp.Pending.NONE }
  let updated := es.set_opt slot (some cleared)
  have inside : slot.val < es.val.length := by
    rw [slice_getElem?_eq_val] at entryAt
    exact (List.getElem?_eq_some_iff.mp entryAt).1
  have refUpdated : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (entryBack updated) =
      ok updated := viewBack updated (by simp [updated, Slice.length, Slice.set_opt_val_eq])
  have atUpdated : updated[slot]? = some cleared :=
    slice_set_opt_some_getElem?_self es slot cleared inside
  obtain ⟨o, rowBack, nativeRead, nativeMut⟩ := laws.rows.1 us.udp.rows slot
  have heq := nativeRead
  rw [read, Result.ok.injEq] at heq
  subst o
  have out : sockets.udp_calls.UdpSockets.outbound udp { us with entries := entryBack updated }
      slot entry.pending.source =
      ok (.Outbound row.port entry.pending.source 0#u8 cleared.hop_limit cleared.df_mode) := by
    unfold sockets.udp_calls.UdpSockets.outbound
    simp only [udpRowsOf] at read
    have stored := atUpdated
    rw [slice_getElem?_eq_val] at stored
    simp [read, refUpdated, core.slice.Slice.get, stored]
  have native :
      sockets.udp_calls.UdpSockets.send_written udp us h =
        (if nextPlace = some entry.pending.place then do
          let (r, tx) ← Queue.reserve (refM udp) (mutM udp) (refP udp) (mutP udp)
            row.tx entry.pending.local entry.pending.remote entry.pending.port
            (.Outbound row.port entry.pending.source 0#u8 cleared.hop_limit cleared.df_mode)
            entry.pending.len
          let reachedUdp := { us.udp with rows := rowBack (some { row with tx := tx }) }
          let after := { us with udp := reachedUdp, entries := entryBack updated }
          match r with
          | none => ok (core.result.Result.Err sockets.udp.UdpSendError.WouldBlock, after)
          | some _ => ok (core.result.Result.Ok (), after)
        else ok (.Err .InvalidCount,
          { us with udp := { us.udp with rows := rowBack (some row) }, entries := entryBack updated })) := by
    unfold sockets.udp_calls.UdpSockets.send_written
    have rm := nativeMut
    simp only [udpMemOf] at rm place
    simp only [rowOf, Std.bind_ok, mut0, core.slice.Slice.get_mut, entryAt, uncurry_apply_pair,
      active, ↓reduceIte]
    change (do
      let _ ← sockets.udp_calls.UdpSockets.outbound udp { us with entries := entryBack updated }
        slot entry.pending.source
      _) = _
    rw [out]
    cases nextPlace with
    | none => simp [rm, place, updated, cleared]
    | some p =>
      by_cases hp : p = entry.pending.place
      · simp [rm, place, hp, updated, cleared, udpMemOf]
        rfl
      · simp [rm, place, hp, updated, cleared]
  constructor
  · rintro ⟨after, run, _⟩ eq
    rw [native, ite_eq_left eq] at run
    obtain ⟨⟨reserved, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases reserved <;> simp at run
  · intro mismatch
    refine ⟨_, native.trans (ite_eq_right mismatch), ?_, updated, cleared, refUpdated, atUpdated, rfl⟩
    exact UdpRowsExtEq.of_row_write_same laws.rows read nativeMut

/-- Refusing the only live datagram empties the selected native queue while
the facade still holds the original reservation. A nonzero reserved offset
then differs from the empty queue's actual placement at zero. -/
theorem udpSockets_send_written_after_refuse_last_invalidCount
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (laws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before staged : UdpSocks} {h : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8}
    (room : UdpPendingRoomReceipt udp before staged h len to_ written)
    (one : room.tx'.len = 1#usize) (active : len ≠ core.num.Usize.MAX)
    (nonzero : room.place ≠ 0#usize) :
    let emptyTx := { room.tx' with start := 0#usize, len := 0#usize, tail := 0#usize }
    let movedRow := { room.row with tx := emptyTx, wait_v6 := .None }
    ∃ moved after,
      Udp.refuse (udpMemOf udp) staged.udp room.slot = ok moved ∧
      (udpRowsOf udp).row moved.rows room.slot = ok (some movedRow) ∧
      (udpRowsOf udp).count moved.rows = (udpRowsOf udp).count staged.udp.rows ∧
      (∀ j, j ≠ room.slot → (udpRowsOf udp).row moved.rows j =
        (udpRowsOf udp).row staged.udp.rows j) ∧
      Queue.place (refM udp) (mutM udp) (refP udp) (mutP udp) emptyTx len = ok (some 0#usize) ∧
      sockets.udp_calls.UdpSockets.send_written udp { staged with udp := moved } h =
        ok (.Err .InvalidCount, after) ∧
      UdpRowsExtEq (udpMemOf udp) moved after.udp ∧
      ∃ es' entry', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok es' ∧
        es'[room.slot]? = some entry' ∧ entry'.pending = sockets.udp.Pending.NONE := by
  dsimp only
  let emptyTx := { room.tx' with start := 0#usize, len := 0#usize, tail := 0#usize }
  let stagedRow := { room.row with tx := room.tx' }
  let movedRow := { stagedRow with tx := emptyTx, wait_v6 := .None }
  have pop : Queue.pop (refM udp) (mutM udp) (refP udp) (mutP udp) room.tx' = ok emptyTx := by
    apply (UdpQueue.pop_effect _ _ _ _ _ _).2
    have fewer : room.tx'.len - 1#usize = ok 0#usize := by
      rw [one]
      obtain ⟨d, run, val⟩ := ok_of_spec
        (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
      have hz : d = 0#usize := by apply UScalar.eq_of_val_eq; simpa using val
      simpa [hz] using run
    exact .last (by rw [one]; decide) fewer rfl
  obtain ⟨o, back, nativeRead, nativeMut⟩ := laws.rows.1 staged.udp.rows room.slot
  have selected := nativeRead
  change (udpRowsOf udp).row staged.udp.rows room.slot = ok o at selected
  rw [room.rowAfter, Result.ok.injEq] at selected
  subst o
  let moved : Udp UM U P Rows Addr := { staged.udp with rows := back (some movedRow) }
  have refuse : Udp.refuse (udpMemOf udp) staged.udp room.slot = ok moved :=
    refuse_spec _ _ _ stagedRow back nativeMut _ pop
  obtain ⟨count, rows⟩ := laws.rows.2.1 staged.udp.rows room.slot stagedRow back nativeMut movedRow
  have readMoved : (udpRowsOf udp).row moved.rows room.slot = ok (some movedRow) := by
    change (udpRowsOf udp).row (back (some movedRow)) room.slot = _
    exact (rows room.slot).trans (ite_eq_left rfl)
  have keepsOther : ∀ j, j ≠ room.slot → (udpRowsOf udp).row moved.rows j =
      (udpRowsOf udp).row staged.udp.rows j := by
    intro j hj
    exact (rows j).trans (ite_eq_right hj)
  have placeZero : Queue.place (refM udp) (mutM udp) (refP udp) (mutP udp) emptyTx len =
      ok (some 0#usize) := by
    apply UdpEffect.queue_place_of_run
    refine .mk (.mk room.viewAfter.hpay room.viewAfter.hmeta) (.empty_fits ?_ rfl ?_)
    · intro hEq
      have lenZero := congrArg UScalar.val hEq
      change (0#usize).val = (Slice.len room.met).val at lenZero
      rw [slice_len_val] at lenZero
      have roomLeft := room.placed.room
      have zeroVal : (0#usize).val = 0 := rfl
      omega
    · change len.val ≤ (Slice.len room.pay').val
      rw [slice_len_val]
      have stagedFits := congrArg List.length room.writtenAt
      simp only [List.length_take, List.length_drop] at stagedFits
      change min len.val (room.pay'.length - room.place.val) = written.length at stagedFits
      rw [room.writtenLen] at stagedFits
      omega
  obtain ⟨es, entry, entryRef, entryAt, pending⟩ := room.pendingStored
  have placeNow : Queue.place (refM udp) (mutM udp) (refP udp) (mutP udp) movedRow.tx
      entry.pending.len = ok (some 0#usize) := by
    rw [pending]
    exact placeZero
  have rowOfMoved : sockets.udp.UdpSockets.row_of udp { staged with udp := moved } h =
      ok (.Ok room.slot) := room.rowOfAfter
  have newer : (some 0#usize : Option Usize) ≠ some entry.pending.place := by
    intro hEq
    have e := Option.some.inj hEq
    rw [pending] at e
    exact nonzero e.symm
  obtain ⟨after, rejects, rows, es', entry', ref', at', cleared⟩ :=
    (udpSockets_send_written_invalidCount_iff_placement_mismatch laws entriesLaw rowOfMoved
      readMoved entryRef entryAt (by rw [pending]; exact active) placeNow).2 newer
  exact ⟨moved, after, refuse, readMoved, count, keepsOther, placeZero, rejects, rows,
    es', entry', ref', at', by rw [cleared]⟩

#print axioms udpSockets_second_send_room_replaces_pending
#print axioms udpSockets_send_written_invalidCount_iff_placement_mismatch
#print axioms udpSockets_send_written_after_refuse_last_invalidCount

end StackGlue.Poll
