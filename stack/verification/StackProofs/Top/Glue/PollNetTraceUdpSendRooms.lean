import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeEffect
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept

/-! # What every standing reservation says, after any public calls

`UdpRoomsMade` holds of every state public calls reach: a place that stands is on a row,
and one taken from 0.0.0.0 is on a row with the permission. A fresh table has no place,
`send_room` makes one that says it, and every other call keeps it or ends it. -/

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
      | room => exact seen.rooms_made entriesLaw (fun i row read => (plain i row read).1) rooms
    | _ => exact gives.elim

#print axioms NativeUdpRoomCall.rooms_made

end StackGlue.Poll
