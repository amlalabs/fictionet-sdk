import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept

/-! # What every standing reservation says, after any public calls

`send_written` queues the reservation in the entry and does not look at it again. So what
the final theorem needs of it has to hold of every state public calls reach:
`UdpRoomsMade`. A fresh table has no reservation, `send_room` makes one that says it, and
every other call keeps it or ends it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {D TM UM TE UE B G C O U P Rows Addr : Type} {R MB : Usize}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpRoomsMade.added {before after : UdpSocks} (rooms : UdpRoomsMade udp before) (entriesLaw : EntriesLaw udp)
    (added : UdpTableAdded udp before after) : UdpRoomsMade udp after := by
  intro new slot entry' read here stands
  obtain ⟨old, _, readOld, _, _⟩ := entriesLaw before.entries
  obtain ⟨new', readNew, size, each⟩ := added.entries old readOld
  obtain rfl := Library.ok_inj (read.symm.trans readNew)
  have inside : slot.val < old.val.length := by
    have := (List.getElem?_eq_some_iff.1 here).1
    have size' : new.val.length = old.val.length := size
    omega
  obtain ⟨e, was⟩ : ∃ e, old.val[slot.val]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨e', there, same_⟩ := each _ e was
  obtain rfl := Option.some.inj (here.symm.trans there)
  have pending : entry'.pending = e.pending := by
    rcases same_ with rfl | ⟨_, none_ | ⟨_, same_⟩⟩
    · rfl
    · exact absurd none_ stands
    · exact same_
  obtain ⟨row, at_, made, boots⟩ := rooms old slot e readOld was (by rw [← pending]; exact stands)
  obtain ⟨deferred, now⟩ := added.some_ slot row at_
  exact ⟨_, now, by rw [pending]; exact made.same_port rfl, by rw [pending]; exact boots⟩

/-- Every public call keeps what the standing reservations say. -/
theorem NativeUdpRoomCall.rooms_made (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (minted : call.Minted)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before.sockets.udp capacity)
    (plain : UdpRowsPlain udp before.sockets.udp) (rooms : UdpRoomsMade udp before.sockets.udp) :
    UdpRoomsMade udp after.sockets.udp := by
  have effect := call.effect storage entriesLaw minted table
  cases effect with
  | steady kept => exact rooms.steady entriesLaw kept
  | added kept => exact rooms.added entriesLaw kept
  | ended _ wrote _ none_ => exact rooms.slot wrote fun stands => absurd none_ stands
  | gave _ _ _ _ got =>
    obtain ⟨written, gives⟩ := got
    cases call with
    | splitSend call =>
      have seen := call.observed storage entriesLaw
      cases call with
      | written => exact gives.elim
      | room => exact seen.rooms_made entriesLaw plain rooms
    | _ => exact gives.elim

#print axioms NativeUdpRoomCall.rooms_made

end StackGlue.Poll
