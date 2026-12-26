import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseNative
import UdpLayer.Lemmas.QueueEntries
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddCompatibility
import FictionetStack.Groups.sockets_udp_UdpSockets_handle_at
import FictionetStack.Groups.sockets_SocketSet_udp_at

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A public close changes only the chosen row backing, entry backing and
occupied count. All native UDP host-wide fields stay at the original values. -/
theorem UdpNativeClose.facade_fields
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {capacity : Usize} {answer : core.result.Result Unit sockets.InvalidHandle}
    (closed : UdpNativeClose udp before after h capacity answer) :
    after = { before with
      udp := { before.udp with rows := after.udp.rows }
      entries := after.entries
      count := after.count } := by
  cases closed with
  | refused _ same => subst after; cases before; rfl
  | @closed mid slot entries entry oldRow _ _ _ _ marked reclaim _ =>
      cases reclaim with
      | kept _ same =>
          subst after
          calc
            mid = { before with udp := { before.udp with rows := mid.udp.rows }, entries := mid.entries } :=
              marked.fields
            _ = _ := by
              have saved := congrArg sockets.udp.UdpSockets.count marked.fields
              rw [saved]
      | freed _ _ final _ _ _ =>
          have count : after.count = core.num.Usize.saturating_sub mid.count 1#usize := by
            have actual := congrArg sockets.udp.UdpSockets.count final
            exact actual
          let common (us : UdpSocks) : UdpSocks :=
            { us with udp := { us.udp with rows := after.udp.rows }, entries := after.entries, count := after.count }
          have midFrame : after = common mid := by
            unfold common
            rw [count]
            exact final
          have beforeFrame := congrArg common marked.fields
          exact midFrame.trans beforeFrame

/-- Empty accepted TX at the selected native row implies immediate physical
reclaim. This is the precise domain of the old immediate-Free projection. -/
theorem socketSet_remove_udp_settled_spec
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Sockets} {h : sockets.UdpHandle} {answer : core.result.Result Unit sockets.InvalidHandle}
    (oldTable : UdpSocketTableInv udp before.udp) (minted : h.tag ≠ 0#u64)
    (empty : ∀ i, sockets.udp.UdpSockets.row_of udp before.udp h = ok (.Ok i) →
      ∀ sock, (udpRowsOf udp).row before.udp.udp.rows i = ok (some sock) → sock.tx.len = 0#usize)
    (run : sockets.SocketSet.remove_udp tcp udp before h = ok (answer, after)) :
    after.tcp = before.tcp ∧ after.config_gen = before.config_gen ∧ after.udp.set = before.udp.set ∧
    after.udp.udp.too_big = before.udp.udp.too_big ∧ after.udp.udp.chosen = before.udp.udp.chosen ∧
    UdpSocketTableInv udp after.udp ∧
    match answer with
    | .Err _ => after = before
    | .Ok _ =>
        ∃ (slot : Usize) (entries finalEntries : Slice sockets.UdpEntry) (oldEntry finalEntry : sockets.UdpEntry),
          udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.udp.entries = ok entries ∧
          udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.udp.entries = ok finalEntries ∧
          slot = UScalar.cast .Usize h.row ∧ entries[slot]? = some oldEntry ∧ finalEntries[slot]? = some finalEntry ∧
          oldEntry.state = sockets.Use.Named ∧ oldEntry.tag = h.tag ∧ finalEntry.state = sockets.Use.Free ∧ finalEntry.tag = 0#u64 ∧
          finalEntry.generation = oldEntry.generation ∧ (∀ j, j ≠ slot → finalEntries[j]? = entries[j]?) ∧
          (∀ sock, (udpRowsOf udp).row after.udp.udp.rows slot = ok (some sock) → sock.tx.len = 0#usize) ∧
          sockets.udp.UdpSockets.row_of udp after.udp h = ok (core.result.Result.Err ()) ∧
          sockets.SocketSet.udp_at tcp udp after slot = ok none := by
  obtain ⟨capacity, table⟩ := oldTable.to_occupied
  obtain ⟨closed, finalTable, shape⟩ := socketSet_remove_udp_native_exact rows entriesLaw table minted run
  have fields := closed.facade_fields
  have sameTcp := congrArg sockets.SocketSet.tcp shape
  have sameGeneration := congrArg sockets.SocketSet.config_gen shape
  have sameSet := congrArg sockets.udp.UdpSockets.set fields
  have sameTooBig := congrArg (fun us : UdpSocks => us.udp.too_big) fields
  have sameChosen := congrArg (fun us : UdpSocks => us.udp.chosen) fields
  refine ⟨sameTcp, sameGeneration, sameSet, sameTooBig, sameChosen, ?_⟩
  cases closed with
  | refused _ noChange =>
      have same : after = before := by rw [shape, noChange]
      exact ⟨same.symm ▸ oldTable, same⟩
  | @closed mid slot entries entry oldRow lookup named _ atSlot marked reclaimed stale =>
      obtain ⟨seen, canonical, oldRead, slotCast, _, oldSlot, _, oldTag⟩ := table.named_of_lookup minted lookup
      have sameEntries := Library.ok_inj (oldRead.symm.trans marked.priorEntries)
      subst seen
      have sameEntry := Option.some.inj (atSlot.symm.trans oldSlot)
      subst entry
      have noTx : udpReclaimLength (oldRow.map UdpQueue.closed) = 0#usize := by
        cases oldRow with
        | none => rfl
        | some sock => exact empty slot lookup sock marked.priorRow
      cases reclaimed with
      | kept why _ =>
          rcases why with illegal | used
          · exact (illegal rfl).elim
          · rw [noTx] at used
            exact (lt_irrefl _ used).elim
      | freed _ _ _ freedRead _ afterRows =>
          let newEntry := { udpClosingEntry canonical with state := sockets.Use.Free }
          let markedEntries := entries.set_opt slot (some (udpClosingEntry canonical))
          let finalEntries := markedEntries.set_opt slot (some newEntry)
          have slotBound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm ▸ atSlot)).1
          have markedBound : slot.val < markedEntries.val.length := by
            simpa only [markedEntries, Slice.set_opt_val_eq, list_set_opt_some, List.length_set] using slotBound
          have finalSlot : finalEntries[slot]? = some newEntry :=
            slice_set_opt_some_getElem?_self markedEntries slot newEntry markedBound
          have finalRead : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.udp.entries = ok finalEntries :=
            freedRead
          have others : ∀ i, i ≠ slot → finalEntries[i]? = entries[i]? := fun i different => by
            rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm different),
              slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm different)]
          have noLeaving : UdpEntriesWithoutLeaving udp after.udp := by
            intro out readEntry e seen
            have exactEntries := Library.ok_inj (readEntry.symm.trans finalRead)
            subst out
            obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp seen
            have jBound : j < 2 ^ UScalarTy.Usize.numBits := by
              have inside := (List.getElem?_eq_some_iff.mp at_).1
              have hostBound := finalEntries.property
              rw [Usize.max, Usize.numBits] at hostBound
              omega
            let i : Usize := Usize.ofNatCore j jBound
            have atIndex : finalEntries[i]? = some e := at_
            by_cases chosen : i = slot
            · rw [chosen] at atIndex
              obtain rfl := Option.some.inj (atIndex.symm.trans finalSlot)
              intro impossible
              cases impossible
            · exact oldTable.without_leaving entries marked.priorEntries e
                (List.mem_of_getElem? (by rw [← slice_getElem?_eq_val, ← others i chosen]; exact atIndex))
          have afterEmpty : ∀ sock, (udpRowsOf udp).row after.udp.udp.rows slot = ok (some sock) →
              sock.tx.len = 0#usize := by
            intro sock row
            rw [afterRows, ite_eq_left rfl] at row
            cases oldRow with
            | none => cases Library.ok_inj row
            | some original =>
                obtain rfl := Option.some.inj (Library.ok_inj row).symm
                exact empty slot lookup original marked.priorRow
          have noPublicHandle : sockets.SocketSet.udp_at tcp udp after slot = ok none := by
            unfold sockets.SocketSet.udp_at sockets.udp.UdpSockets.handle_at
            rw [finalRead, Std.bind_ok]
            simp only [core.slice.Slice.get, finalSlot, Std.bind_ok, newEntry]
            unfold sockets.row_u32
            simp only [lift, Std.bind_ok]
            split <;> simp only [Std.bind_ok]
          exact ⟨finalTable.to_legacy noLeaving, slot, entries, finalEntries, canonical, newEntry,
            marked.priorEntries, freedRead, slotCast, atSlot, finalSlot, named, oldTag, rfl, rfl, rfl, others,
            afterEmpty, stale, noPublicHandle⟩

#print axioms UdpNativeClose.facade_fields
#print axioms socketSet_remove_udp_settled_spec

end StackGlue.Poll
