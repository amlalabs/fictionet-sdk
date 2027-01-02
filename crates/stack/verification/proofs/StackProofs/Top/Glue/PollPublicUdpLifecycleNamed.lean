import FictionetStack.Groups.sockets_UdpHandle
import FictionetStack.Groups.sockets_UdpHandle
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy

/-! # The entry a handle names -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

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
        | Free =>
            rw [state] at info
            exact (minted (same.symm.trans info.1)).elim
        | Leaving =>
            rw [state] at info
            exact (minted (same.symm.trans info.2.1)).elim
      · simp only [same, ↓reduceIte] at read
        cases Library.ok_inj read

end StackGlue.Poll
