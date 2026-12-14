import StorageLaws
import FictionetStack.Groups.sockets_udp_UdpSockets_note_icmp

/-! Reading an ICMP error back from the typed socket entries. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {UM UE U P D A : Type}
variable (udp : sockets.UdpMemory UM UE U P D A)

/-- An ICMP notice writes only the entry for a named socket. The layer
state and all other socket-set fields are framed by the update. -/
theorem socket_note_icmp_eq
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (s : sockets.udp.UdpSockets UM UE U P D A) (slot : Usize)
    (message : fictionet_interface_datagrams.IcmpMessage) :
    ∃ (entries : Slice sockets.UdpEntry) (back : Slice sockets.UdpEntry → UE),
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref s.entries = ok entries ∧
      let written := entries.set_opt slot (entries[slot]?.map fun entry =>
        match entry.state with
        | .Named => { entry with icmp := some message }
        | .Free | .Leaving => entry)
      sockets.udp.UdpSockets.note_icmp udp s slot message = ok { s with entries := back written } ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (back written) = ok written := by
  obtain ⟨entries, back, read, edit, view⟩ := law s.entries
  refine ⟨entries, back, read, ?_, ?_⟩
  · unfold sockets.udp.UdpSockets.note_icmp
    rw [edit, Std.bind_ok, uncurry_apply_pair]
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair]
    cases hit : entries[slot]? with
    | none => rfl
    | some entry =>
      cases entry with
      | mk tag generation state icmp hop limit pending =>
        cases state <;> simp [Option.map]
  · apply view
    simp [Slice.length, Slice.set_opt_val_eq]

#print axioms socket_note_icmp_eq

end StackGlue
