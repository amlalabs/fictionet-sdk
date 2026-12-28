import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten

/-! # From a reservation to its datagram

`UdpRoomStands` is what one accepted `send_room` leaves for a later `send_written`,
whatever calls come between the two, as long as they keep it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)

/-- `handle` has the reservation `pending` on its row `row`, and the run holds
`written`. -/
structure UdpRoomStands (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (handle : sockets.UdpHandle) (slot : Usize) (row : Socket U P) (pending : sockets.udp.Pending)
    (written : Slice U8) : Prop where
  entry : ∃ entry, UdpSplitEntryAt udp table handle slot entry ∧ entry.pending = pending
  active : pending.len ≠ core.num.Usize.MAX
  length : written.length = pending.len.val
  read : (rowsOf udp).row table.udp.rows slot = ok (some row)
  bytes : ∃ octets, (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok octets ∧
    pending.place.val + pending.len.val ≤ octets.length ∧
    udpRunAt octets.val pending.place.val pending.len.val = written.val

/-- Writes to another place of the entries and to another row keep it. -/
theorem UdpRoomStands.after_other {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot at_ : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} {entry next : sockets.UdpEntry}
    (stands : UdpRoomStands udp before handle slot row pending written) (other : slot ≠ at_)
    (entries : UdpSplitEntryWritten udp before.entries after.entries at_ entry next)
    (rows : (rowsOf udp).row after.udp.rows slot = (rowsOf udp).row before.udp.rows slot) :
    UdpRoomStands udp after handle slot row pending written := by
  obtain ⟨e, selected, isPending⟩ := stands.entry
  exact ⟨⟨e, entries.selects_other selected other, isPending⟩, stands.active, stands.length,
    rows.trans stands.read, stands.bytes⟩

end StackGlue.Poll
