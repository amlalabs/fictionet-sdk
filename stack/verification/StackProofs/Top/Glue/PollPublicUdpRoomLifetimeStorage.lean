import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeLedger
import StackProofs.Top.Glue.PollPublicUdpSplitSendStorage

/-! # A UDP room through any public calls, on owned and on borrowed memory

`UdpRoomAnswer` is the answer of the next `send_written`, read from the room the ledger
gives and from the row as it is then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Answer

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What the next `send_written` of `handle` answers, whatever the stack is then. With a
room: what `UdpRoomCommits` says of the row as it is then. With none: `InvalidHandle` or
`InvalidCount`. -/
def UdpRoomAnswer (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : sockets.udp.UdpSockets UM UE U P Rows Addr)
    (handle : sockets.UdpHandle) (room : Option (Usize × sockets.udp.Pending × Slice U8)) : Prop :=
  ∀ {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS), match room with
  | some (slot, pending, written) => ∃ row entry, (rowsOf udp).row table.udp.rows slot = ok (some row) ∧
      UdpSplitEntryAt udp table handle slot entry ∧ entry.pending = pending ∧
      UdpRoomCommits udp table st handle slot row entry written
  | none => ∃ after, after.udp = table.udp ∧
      (sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()) ∧ after = table ∧
          sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidHandle, after) ∨
        sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidCount, after))

/-- After any history of public calls, the next `send_written` answers as the ledger says. -/
theorem udp_room_ledger_answer (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {start last : State}
    (calls : NativeUdpRoomCalls driver tcp udp start last) (minted : calls.All fun call => call.Minted)
    (queues : calls.GivesFrom) {capacity : Usize} (table : UdpSocketOccupiedTable udp start.sockets.udp capacity)
    {handle : sockets.UdpHandle} (named : handle.tag ≠ 0#u64) (fresh : UdpRoomOver udp start.sockets.udp handle) :
    ∃ room, UdpRoomLedger handle calls room ∧ UdpRoomAnswer udp last.sockets.udp handle room := by
  obtain ⟨_, _, room, ledger, holds⟩ := udp_room_ledger storage entriesLaw calls minted queues table named fresh
  refine ⟨room, ledger, fun st => ?_⟩
  cases room with
  | none => exact UdpRoomOver.written storage entriesLaw holds st
  | some loan =>
    obtain ⟨slot, pending, written⟩ := loan
    obtain ⟨row, live⟩ := holds
    obtain ⟨entry, answer⟩ := live.commit storage entriesLaw st
    exact ⟨row, entry, live.stands.read, answer⟩

end Answer

variable {R MB : Usize} {D TM TE B G C O : Type} {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}

theorem udp_room_ledger_owned (boot : Bootstrap)
    {start last : EgressState R MB D TM Unit TE (alloc.vec.Vec sockets.UdpEntry) B G C O (alloc.vec.Vec Meta)
      (alloc.vec.Vec U8) (alloc.vec.Vec (Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8))) UdpAddresses}
    (calls : NativeUdpRoomCalls driver tcp (vecUdpSocketsMemory boot) start last)
    (minted : calls.All fun call => call.Minted) (queues : calls.GivesFrom) {capacity : Usize}
    (table : UdpSocketOccupiedTable (vecUdpSocketsMemory boot) start.sockets.udp capacity)
    {handle : sockets.UdpHandle} (named : handle.tag ≠ 0#u64)
    (fresh : UdpRoomOver (vecUdpSocketsMemory boot) start.sockets.udp handle) :
    ∃ room, UdpRoomLedger handle calls room ∧
      UdpRoomAnswer (vecUdpSocketsMemory boot) last.sockets.udp handle room := by
  exact udp_room_ledger_answer (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot) calls minted queues table named fresh

theorem udp_room_ledger_borrowed (boot : Bootstrap)
    {start last : EgressState R MB D TM Unit TE (Slice sockets.UdpEntry) B G C O (Slice Meta) (Slice U8)
      (Slice (Socket (Slice Meta) (Slice U8))) UdpAddresses}
    (calls : NativeUdpRoomCalls driver tcp (borrowUdpSocketsMemory boot) start last)
    (minted : calls.All fun call => call.Minted) (queues : calls.GivesFrom) {capacity : Usize}
    (table : UdpSocketOccupiedTable (borrowUdpSocketsMemory boot) start.sockets.udp capacity)
    {handle : sockets.UdpHandle} (named : handle.tag ≠ 0#u64)
    (fresh : UdpRoomOver (borrowUdpSocketsMemory boot) start.sockets.udp handle) :
    ∃ room, UdpRoomLedger handle calls room ∧
      UdpRoomAnswer (borrowUdpSocketsMemory boot) last.sockets.udp handle room := by
  exact udp_room_ledger_answer (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot) calls minted queues table
    named fresh

end StackGlue.Poll
