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

/-- The entry the lookup selects for a minted UDP handle is the one the handle names. -/
theorem udp_selected_named {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot)) :
    ∃ entries entry, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.sockets.udp.entries = ok entries ∧
      entries.val[slot.val]? = some entry ∧ slot.val = handle.row.val ∧ UdpNamed before.sockets handle entry := by
  obtain ⟨entries, read, found⟩ := udpSockets_lookup p.storage.udpEntries before.sockets.udp handle
  rcases found with ⟨refused, -⟩ | ⟨slot', entry, selected', place, here, tag⟩
  · cases Library.ok_inj (refused.symm.trans selected)
  · cases Library.ok_inj (selected'.symm.trans selected)
    exact ⟨entries, entry, read, here, place, minted, ⟨entries, read, by rw [← place]; exact here⟩, tag⟩

#print axioms udp_selected_named

end StackAccept
