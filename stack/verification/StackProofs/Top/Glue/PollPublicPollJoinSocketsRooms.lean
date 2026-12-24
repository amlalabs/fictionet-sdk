import StackProofs.Top.Glue.PollNetTraceUdpRooms
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame

/-! # A step that ages the UDP table keeps every room as it was made -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpTableAged.rooms {before after : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (aged : UdpTableAged udp before after)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (rooms : UdpRoomsMade udp before) : UdpRoomsMade udp after := by
  refine rooms.carried fun new slot entry read here _ => ?_
  obtain ⟨old, _, readOld, _⟩ := entries before.entries
  obtain ⟨new', readNew, size, each⟩ := aged.entries old readOld
  obtain rfl := Library.ok_inj (read.symm.trans readNew)
  have inside : slot.val < old.val.length := by
    have := (List.getElem?_eq_some_iff.mp here).1
    simp only [Slice.length] at size
    omega
  have there := List.getElem?_eq_getElem inside
  obtain ⟨now, here', change_⟩ := each slot.val _ there
  obtain rfl := Option.some.inj (here.symm.trans here')
  refine ⟨old, _, readOld, there, ?_, fun row at_ _ => ?_⟩
  · rcases change_ with same_ | ⟨_, _, same_⟩ <;> rw [same_]
  · obtain ⟨next, reads, one⟩ := aged.rows.some_ slot row at_
    exact ⟨next, reads, one.port, one.address, fun _ held => aged.rows.permitted at_ held reads⟩

#print axioms UdpTableAged.rooms

end StackGlue.Poll
