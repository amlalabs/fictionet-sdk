import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePlace
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFilled

/-! # The octets a caller writes between `send_room` and `send_written`

They go into free room of the row: no queued datagram has an octet there. So every queue
reads as the same datagrams with the same octets, and nothing else of the table changes
but the socket's own reservation. `send_written` then appends exactly those octets. -/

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
  | ends _ _ _ h | unheld _ _ _ _ _ _ h | full _ _ _ _ h => exact kept h
  | @room after slot entry row tx loc check place first old selected found placed read shown filled rows entries frame =>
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

/-- A taken `send_written` after it: the datagrams that were queued keep their places and
their octets, and the new one is last, with the octets the caller wrote. No other row and
no other field changes. -/
theorem UdpRoomLive.written_appends {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp before handle slot row pending written)
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (.Ok (), after)) :
    ∃ entry tx es met met' pay, UdpSplitEntryAt udp before handle slot entry ∧ entry.pending = pending ∧
      View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        row.tx es met pay ∧
      View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        tx (es ++ [udpSplitMeta row entry]) met' pay ∧
      octetsOf pay.val (udpSplitMeta row entry) = written.val ∧
      UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx } ∧
      after.udp = { before.udp with rows := after.udp.rows } := by
  obtain ⟨q, es, met, pay, view, found, aged⟩ := live.home
  obtain ⟨_, es', met', now, _, _⟩ := aged.view view
  have frame : after.udp = { before.udp with rows := after.udp.rows } := by
    cases udpSockets_send_written_call storage entriesLaw ran with
    | queued _ _ _ _ _ _ _ frame => rw [frame]
  rcases live.stands.written_call storage entriesLaw ran with
    ⟨_, entry, tx, octets, selected, pend, rows, appended, read, bytes⟩ | ⟨h, _⟩
  · have placed : udpTxPlace (memOf udp) row.tx pending.len = ok (some pending.place) := by
      cases udpSockets_send_written_call storage entriesLaw ran with
      | queued sel _ placed _ _ rows' =>
        obtain ⟨rfl, rfl⟩ := selected.unique sel
        obtain rfl := Option.some.inj (Library.ok_inj (live.stands.read.symm.trans rows'.read))
        rw [pend] at placed; exact placed
    obtain ⟨met'', view'⟩ := appended.view (m := udpSplitMeta row entry) now (by
      show udpTxPlace (memOf udp) row.tx entry.pending.len = ok (some entry.pending.place)
      rw [pend]; exact placed)
    obtain rfl := Library.ok_inj (view'.hpay.symm.trans read)
    exact ⟨entry, tx, es', met', met'', _, selected, pend, now, view', bytes, rows, frame⟩
  · cases h

end StackGlue.Poll
