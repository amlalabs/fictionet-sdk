import StackProofs.Top.Glue.PollPublicUdpLifecycleRemove
import FictionetStack.Groups.sockets_udp_UdpSockets_row_of
import FictionetStack.Groups.sockets_SocketSet_remove_udp
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_close

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Minted tags are nonzero, so a successful lookup of such a handle is a
Named entry even while other entries are leaving and retaining transmit data. -/
theorem UdpSocketOccupiedTable.named_of_lookup
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {capacity at_ : Usize}
    {h : sockets.UdpHandle} (table : UdpSocketOccupiedTable udp us capacity) (minted : h.tag ≠ 0#u64)
    (read : sockets.udp.UdpSockets.row_of udp us h = ok (.Ok at_)) :
    ∃ entries entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok entries ∧
      at_ = UScalar.cast .Usize h.row ∧ at_.val < capacity.val ∧
      entries[at_]? = some entry ∧ entry.state = .Named ∧ entry.tag = h.tag := by
  obtain ⟨entries, entriesRead, length, _, facts⟩ := table.backing
  unfold sockets.udp.UdpSockets.row_of at read
  simp only [lift, entriesRead, Std.bind_ok, core.slice.Slice.get] at read
  cases atRow : entries[UScalar.cast .Usize h.row]? with
  | none =>
      rw [atRow] at read
      cases Library.ok_inj read
  | some entry =>
      rw [atRow] at read
      by_cases same : entry.tag = h.tag
      · simp only [same, ↓reduceIte] at read
        obtain rfl := core.result.Result.Ok.inj (Library.ok_inj read)
        have inside : (UScalar.cast .Usize h.row).val < capacity.val := by
          rw [← length, Slice.length]
          exact (List.getElem?_eq_some_iff.mp (by rw [← slice_getElem?_eq_val]; exact atRow)).1
        have info := facts _ entry inside atRow
        refine ⟨entries, entry, entriesRead, rfl, inside, atRow, ?_, same⟩
        cases state : entry.state with
        | Named => rfl
        | Free | Leaving =>
            rw [state] at info
            exact (minted (same.symm.trans info.1)).elim
      · simp only [same, ↓reduceIte] at read
        cases Library.ok_inj read

private theorem stale_of_zero_entry
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {h : sockets.UdpHandle}
    {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    (minted : h.tag ≠ 0#u64)
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok entries)
    (selected : entries[UScalar.cast .Usize h.row]? = some entry) (cleared : entry.tag = 0#u64) :
    sockets.udp.UdpSockets.row_of udp us h = ok (.Err ()) := by
  unfold sockets.udp.UdpSockets.row_of
  simp only [lift, read, Std.bind_ok, core.slice.Slice.get, selected, cleared, Ne.symm minted, ite_false]

/-- The actual public close refuses a stale handle without changing storage,
or retires an authentic selected handle and preserves accepted sends through
the same native close/reclaim branches. -/
inductive UdpNativeClose (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : UdpSocks) (h : sockets.UdpHandle) (capacity : Usize) :
    core.result.Result Unit sockets.InvalidHandle → Prop where
  | refused (lookup : sockets.udp.UdpSockets.row_of udp before h = ok (.Err ())) (same : after = before) :
      UdpNativeClose udp before after h capacity (.Err ())
  | closed {mid : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
      {oldRow : Option (Socket U P)}
      (lookup : sockets.udp.UdpSockets.row_of udp before h = ok (.Ok slot))
      (named : entry.state = .Named) (bound : slot.val < capacity.val)
      (oldEntry : entries[slot]? = some entry)
      (marked : UdpMarkedClosing udp before mid slot entries entry oldRow)
      (settled : UdpReclaimBranch udp mid after slot (entries.set_opt slot (some (udpClosingEntry entry)))
        (udpClosingEntry entry) (oldRow.map UdpQueue.closed))
      (stale : sockets.udp.UdpSockets.row_of udp after h = ok (.Err ())) :
      UdpNativeClose udp before after h capacity (.Ok ())

theorem udpSockets_close_native_exact
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {capacity : Usize} {h : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : h.tag ≠ 0#u64)
    (run : sockets.udp_calls.UdpSockets.close udp before h = ok (answer, after)) :
    UdpNativeClose udp before after h capacity answer ∧ UdpSocketOccupiedTable udp after capacity := by
  unfold sockets.udp_calls.UdpSockets.close at run
  obtain ⟨picked, lookup, run⟩ := Library.bind_ok_inv run
  cases picked with
  | Err err =>
      cases err
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, Std.bind_ok] at run
      obtain ⟨residual, converted, run⟩ := Library.bind_ok_inv run
      obtain ⟨errValue, wasUnit, converted⟩ := Library.bind_ok_inv converted
      obtain rfl := Library.ok_inj wasUnit
      obtain rfl := Library.ok_inj converted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨.refused lookup rfl, table⟩
  | Ok slot =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
      obtain ⟨returned, remove, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      obtain ⟨entries, entry, entriesRead, exactSlot, inside, entryRead, named, _⟩ :=
        table.named_of_lookup minted lookup
      obtain ⟨mid, row, marked, _, settled⟩ := udpSockets_remove_exact rows entriesLaw entriesRead entryRead remove
      have markedTable := marked.preserves_occupancy table entriesRead entryRead named
      have slotBound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm ▸ entryRead)).1
      have markedEntry := slice_set_opt_some_getElem?_self entries slot (udpClosingEntry entry) slotBound
      have final := settled.preserves_occupancy markedTable marked.entriesRead markedEntry
      have stale : sockets.udp.UdpSockets.row_of udp returned h = ok (.Err ()) := by
        subst slot
        cases settled with
        | kept _ same =>
            rw [same]
            exact stale_of_zero_entry minted marked.entriesRead markedEntry rfl
        | freed _ _ _ freedRead _ _ =>
            have slotBound' : (UScalar.cast .Usize h.row).val <
                (entries.set_opt (UScalar.cast .Usize h.row) (some (udpClosingEntry entry))).val.length := by
              simpa only [Slice.set_opt_val_eq, list_set_opt_some, List.length_set] using slotBound
            exact stale_of_zero_entry minted freedRead (slice_set_opt_some_getElem?_self _ _ _ slotBound') rfl
      exact ⟨.closed lookup named inside entryRead marked settled stale, final⟩

theorem socketSet_remove_udp_native_exact
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp)) (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Sockets} {capacity : Usize} {h : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (table : UdpSocketOccupiedTable udp before.udp capacity) (minted : h.tag ≠ 0#u64)
    (run : sockets.SocketSet.remove_udp tcp udp before h = ok (answer, after)) :
    UdpNativeClose udp before.udp after.udp h capacity answer ∧ UdpSocketOccupiedTable udp after.udp capacity ∧
      after = { before with udp := after.udp } := by
  unfold sockets.SocketSet.remove_udp at run
  obtain ⟨⟨res, us⟩, close, rest⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨(udpSockets_close_native_exact rows entriesLaw table minted close).1,
    (udpSockets_close_native_exact rows entriesLaw table minted close).2, rfl⟩

#print axioms UdpSocketOccupiedTable.named_of_lookup
#print axioms udpSockets_close_native_exact
#print axioms socketSet_remove_udp_native_exact

end StackGlue.Poll
