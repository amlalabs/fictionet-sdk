import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePlace
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFilled

/-! # The octets a caller writes between `send_room` and `send_written`

They go into free room of the row: no queued datagram has an octet there. So every queue
reads as the same datagrams with the same octets, and nothing else of the table changes
but the socket's own reservation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- One `send_room`, whatever it answers, with what its caller then writes. -/
theorem UdpSendRoomCall.filled {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : UdpSocks} {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo} {written : Slice U8}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (call : UdpSendRoomCall udp before st handle len to_ written answer after)
    (length : ∀ first, answer = .Ok first → written.length = first.length) :
    UdpFilled (memOf udp) before.udp after.udp := by
  have same_ : ∀ q : Queue U P, UdpTxFilled (memOf udp) q q := fun q =>
    ⟨rfl, fun es met pay view => ⟨pay, view, rfl, fun _ _ => rfl⟩⟩
  have kept : UdpRoomRefused udp before after → UdpFilled (memOf udp) before.udp after.udp := fun h =>
    ⟨by rw [h.frame], h.rows.count, fun i none_ => (h.rows.rows i).trans none_, fun i row read =>
      ⟨row.tx, (h.rows.rows i).trans read, same_ _⟩⟩
  cases call with
  | invalidHandle | noRow =>
    exact ⟨rfl, rfl, fun _ h => h, fun _ row read => ⟨row.tx, read, same_ _⟩⟩
  | ends _ _ _ h | unheld _ _ _ _ _ h | full _ _ _ _ h => exact kept h
  | @room after slot entry row tx loc check place first old selected found placed read shown filled rows entries frame held =>
    refine ⟨by rw [frame], rows.count, fun i none_ => ?_, fun i other at_ => ?_⟩
    · have elsewhere : i ≠ slot := by rintro rfl; cases Library.ok_inj (none_.symm.trans rows.read)
      exact (rows.other i elsewhere).trans none_
    · by_cases here : i = slot
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (at_.symm.trans rows.read))
        refine ⟨tx, rows.wrote, filled.queue, fun es met pay view => ?_⟩
        have size : written.length = len.val := (length first rfl).trans shown.2
        obtain ⟨pay', view', same_⟩ := filled.keeps size view placed
        exact ⟨pay', view', (filled.outside view.hpay view'.hpay).1, same_⟩
      · exact ⟨other.tx, (rows.other i here).trans at_, same_ _⟩

end StackGlue.Poll
