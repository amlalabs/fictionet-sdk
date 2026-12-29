import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpSplitSendCommit
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # `send_written` and `send_slice`

A `send_slice` takes the socket's reservation away. And a `send_written` that queues
a datagram does what a `send_slice` of the octets in the run, to where the
reservation is for, does at that moment. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- What any `send_slice` does to the reservations: none for a handle that names no
socket; else the socket's own is gone, whatever the answer, and no other entry or row
changes. -/
inductive UdpSendSliceGivesUp (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    (handle : sockets.UdpHandle) (after : UdpSocks) : Prop
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) (same_ : after = before)
  | named {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry { entry.pending with len := core.num.Usize.MAX }))
      (rows : ∀ j, j ≠ slot → (rowsOf udp).row after.udp.rows j = (rowsOf udp).row before.udp.rows j)

theorem udpSockets_send_slice_gives_up {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {i : ifaceOn! lm RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp lm.mem before i handle data to_ = ok (answer, after)) :
    UdpSendSliceGivesUp udp before handle after := by
  cases udpSockets_send_slice_call storage.rows entriesLaw ran with
  | invalidHandle refused => exact .invalidHandle refused rfl
  | refused selected _ entries frame => exact .named selected entries fun _ _ => by rw [frame]
  | full selected _ _ _ _ mutRow entries frame =>
    exact .named selected entries fun j _ => by
      rw [frame]; exact (udpSplitRowsSame_of_back storage.rows mutRow).rows j
  | queued selected _ _ _ rows entries => exact .named selected entries rows.other

end StackGlue.Poll
