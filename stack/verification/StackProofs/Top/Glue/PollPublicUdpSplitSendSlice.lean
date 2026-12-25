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

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- What any `send_slice` does to the reservations: none for a handle that names no
socket; else the socket's own is gone, whatever the answer, and no other entry or row
changes. -/
inductive UdpSendSliceGivesUp (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    (handle : sockets.UdpHandle) (after : UdpSocks) : Prop
  | invalidHandle (refused : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ())) (same_ : after = before)
  | named {slot : Usize} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry { entry.pending with len := core.num.Usize.MAX, bootstrap := false }))
      (rows : ∀ j, j ≠ slot → (rowsOf udp).row after.udp.rows j = (rowsOf udp).row before.udp.rows j)

theorem udpSockets_send_slice_gives_up {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after)) :
    UdpSendSliceGivesUp udp before handle after := by
  cases udpSockets_send_slice_call storage.rows entriesLaw ran with
  | invalidHandle refused => exact .invalidHandle refused rfl
  | refused selected _ entries frame => exact .named selected entries fun _ _ => by rw [frame]
  | full selected _ _ _ _ mutRow entries frame =>
    exact .named selected entries fun j _ => by
      rw [frame]; exact (udpSplitRowsSame_of_back storage.rows mutRow).rows j
  | queued selected _ _ _ rows entries => exact .named selected entries rows.other

/-- After a `send_slice`, taken or refused, `send_written` is `InvalidCount`. -/
theorem udpSockets_send_written_after_slice {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after))
    {R' M' : Std.Usize} (later : fictionet_stack.Stack R' M') :
    ∃ final, sockets.udp_calls.UdpSockets.send_written udp after later handle =
      ok (.Err .InvalidCount, final) := by
  cases udpSockets_send_slice_gives_up storage entriesLaw ran with
  | invalidHandle refused => rw [named] at refused; cases Library.ok_inj refused
  | named selected entries =>
    exact udpSockets_send_written_of_none entriesLaw (entries.selects selected rfl) rfl

/-- A taken `send_written` is the `send_slice` of the octets in the run, to where the
reservation is for: the UDP layer is the same after either, and so is every other field
but the spent reservation. So what is proved of a taken `send_slice` holds of it. -/
theorem udpSockets_send_written_as_slice {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    (keeps : SliceKeeps (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} (stands : UdpRoomStands udp before handle slot row pending written)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (.Ok (), after)) :
    ∃ sliced, sockets.udp_calls.UdpSockets.send_slice udp before st handle written pending.to =
      ok (.Ok (), sliced) ∧ sliced.udp = after.udp ∧ sliced = { after with entries := sliced.entries } := by
  obtain ⟨entry, selected, rfl⟩ := stands.entry
  obtain ⟨pay', readPay, _, inside⟩ := stands.bytes
  have size : Slice.len written = entry.pending.len :=
    UScalar.eq_of_val_eq ((UdpLayerRfc.slice_len_val written).trans stands.length)
  obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (stands.read.symm.trans readRow)
  cases udpSockets_send_written_call storage entriesLaw ran with
  | @queued _ slot' entry' row' tx loc check sel _ placed reserved _ rows _ _ found goes =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (stands.read.symm.trans rows.read))
    have now := UdpEndsNow.taken (slot := slot') rows.read found goes
    obtain ⟨entries, ran'⟩ := udpSockets_send_written_writes storage entriesLaw selected stands.active mutRow placed
      now reserved
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran.symm.trans ran'))
    obtain rfl := Library.ok_inj (view.hpay.symm.trans readPay)
    have push := udpQueue_push_of_reserve storage.metas storage.payload keeps view
      (by rw [size]; exact reserved) (by rw [stands.length]; exact inside)
    obtain ⟨es, entriesBack, readEs, mutEs, _⟩ := entriesLaw before.entries
    obtain ⟨_, readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    exact ⟨_, udpSockets_send_slice_of_push selected.selected mutEs at_ (by rw [size]; exact now) mutRow push,
      rfl, rfl⟩

end StackGlue.Poll
