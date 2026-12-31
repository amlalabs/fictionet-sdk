import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpLookup

/-! # The lookup of the UDP table and the entry a handle names

The entry `row_of` selects for a minted UDP handle is the one the handle names, in the handle's row.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- The row the lookup selects is the handle's, and its entry has the handle's tag. -/
theorem udp_selected {table : p.UdpTable} {handle : sockets.UdpHandle} {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Ok slot)) :
    slot.val = handle.row.val ∧
      ∃ es e, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es ∧
        es.val[slot.val]? = some e ∧ e.tag = handle.tag := by
  obtain ⟨entries, read, found⟩ := udpSockets_lookup p.storage.udpEntries table handle
  rcases found with ⟨refused, -⟩ | ⟨slot', entry, selected', place, here, tag⟩
  · cases Library.ok_inj (refused.symm.trans selected)
  · cases Library.ok_inj (selected'.symm.trans selected)
    exact ⟨place, entries, entry, read, here, tag⟩

/-- The entry the lookup selects for a minted UDP handle is the one the handle names. -/
theorem udp_selected_named {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot)) :
    ∃ entries entry,
      p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.sockets.udp.entries = ok entries ∧
      entries.val[slot.val]? = some entry ∧ slot.val = handle.row.val ∧ UdpNamed before.sockets handle entry := by
  obtain ⟨place, entries, entry, read, here, tag⟩ := udp_selected selected
  exact ⟨entries, entry, read, here, place, minted, ⟨entries, read, by rw [← place]; exact here⟩, tag⟩

/-- A handle that names an entry is not refused by the lookup. -/
theorem udp_named_not_refused {table : p.UdpTable} {handle : sockets.UdpHandle} {es : Slice sockets.UdpEntry}
    {e : sockets.UdpEntry} (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es)
    (here : es.val[handle.row.val]? = some e) (tag : e.tag = handle.tag)
    (refused : sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Err ())) : False := by
  obtain ⟨entries, read', found⟩ := udpSockets_lookup p.storage.udpEntries table handle
  cases Library.ok_inj (read.symm.trans read')
  rcases found with ⟨-, other⟩ | ⟨slot, entry, selected, -⟩
  · exact other e here tag
  · cases Library.ok_inj (refused.symm.trans selected)

/-- The handle of a socket the program holds selects its row. -/
theorem UdpNamed.selects {handle : sockets.UdpHandle} {entry : sockets.UdpEntry} (named : UdpNamed before.sockets handle entry)
    {slot : Usize} (place : slot.val = handle.row.val) : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry := by
  obtain ⟨-, ⟨entries, read, here⟩, tag⟩ := named
  obtain ⟨_, again, found⟩ := udpSockets_lookup p.storage.udpEntries before.sockets.udp handle
  rcases found with ⟨refused, -⟩ | ⟨slot', _, selected, place', -⟩
  · exact (udp_named_not_refused read here tag refused).elim
  · obtain rfl : slot' = slot := UScalar.eq_of_val_eq (place'.trans place.symm)
    exact ⟨selected, place, ⟨entries, read, by rw [place]; exact here⟩, tag⟩

#print axioms udp_selected_named

end StackAccept
