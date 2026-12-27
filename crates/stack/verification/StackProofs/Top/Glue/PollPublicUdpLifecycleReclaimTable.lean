import StackProofs.Top.Glue.PollPublicUdpLifecycleReclaim
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyWrite

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- An actual allocation-scan reclaim preserves occupied count coherence and
physical capacity. A selected row with unsettled TX remains unchanged. -/
theorem UdpReclaimBranch.preserves_occupancy
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {capacity slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    {oldRow : Option (Socket U P)}
    (table : UdpSocketOccupiedTable udp before capacity)
    (entriesRead : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (entryRead : entries[slot]? = some entry)
    (changed : UdpReclaimBranch udp before after slot entries entry oldRow) :
    UdpSocketOccupiedTable udp after capacity := by
  cases changed with
  | kept _ same => simpa only [same] using table
  | freed leaving empty fields entriesAfter rowsCount reads =>
      obtain ⟨seen, seenRead, length, _, facts⟩ := table.backing
      obtain rfl := Library.ok_inj (seenRead.symm.trans entriesRead)
      have inside : slot.val < capacity.val := by
        rw [← length, Slice.length]
        exact (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val seen slot).symm ▸ entryRead)).1
      have oldFacts := facts slot entry inside entryRead
      rw [leaving] at oldFacts
      have count := congrArg sockets.udp.UdpSockets.count fields
      have set := congrArg sockets.udp.UdpSockets.set fields
      refine table.write_slot entriesRead entryRead entriesAfter rowsCount
        (fun _ other => by rw [reads, ite_eq_right other]) set ?_ ?_
      · rw [count]
        simp [udpEntryOccupied, leaving, Library.usize_saturating_sub_val]
      · refine ⟨oldFacts.1, fun sock row => ?_⟩
        rw [reads, ite_eq_left rfl] at row
        cases oldRow with
        | none => cases Library.ok_inj row
        | some old =>
            obtain rfl := Option.some.inj (Library.ok_inj row).symm
            exact empty

#print axioms UdpReclaimBranch.preserves_occupancy

end StackGlue.Poll
