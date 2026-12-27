import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # The standing reservations across a call

The calls on one entry, the close and the end of the permission, each by
`UdpRoomsMade.carried`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp

/-- The entries as they were, and every row with its port and its address. -/
theorem UdpRoomsMade.sameEntries {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    (rooms : UdpRoomsMade udp before) (entries : after.entries = before.entries)
    (rows : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
      ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ next.port = row.port ∧
        next.address = row.address) :
    UdpRoomsMade udp after :=
  rooms.carried fun new slot entry read here _ => ⟨new, entry, by rw [← entries]; exact read, here, rfl,
    fun row at_ _ => (rows slot row at_).imp fun _ kept => ⟨kept.1, kept.2.1, kept.2.2⟩⟩

/-- One entry written over one with the same reservation. -/
theorem UdpRoomsMade.entryWritten {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {at_ : Usize} {entry next : sockets.UdpEntry} (rooms : UdpRoomsMade udp before)
    (fields : after = { before with entries := after.entries })
    (written : UdpEntryWritten udp before.entries after.entries at_ entry next) (pending : next.pending = entry.pending) :
    UdpRoomsMade udp after := by
  obtain ⟨old, new, readOld, readNew, was, value⟩ := written
  refine rooms.carried fun new' slot entry' read here _ => ?_
  obtain rfl := Library.ok_inj (readNew.symm.trans read)
  have rows : ∀ row, (rowsOf udp).row before.udp.rows slot = ok (some row) → row.port ≠ 0#u16 →
      ∃ next, (rowsOf udp).row after.udp.rows slot = ok (some next) ∧ UdpRoomRowKept row next :=
    fun row at_ _ => ⟨row, by rw [fields]; exact at_, .refl row⟩
  rw [value] at here
  by_cases same_ : at_.val = slot.val
  · rw [← same_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at here
    obtain rfl := Option.some.inj here
    exact ⟨old, entry, readOld, by rw [← same_]; exact was, pending, rows⟩
  · rw [List.getElem?_set_ne same_] at here
    exact ⟨old, entry', readOld, here, rfl, rows⟩

/-- The closed entry loses its reservation, and no other row or entry changes. -/
theorem UdpCloseOutcome.rooms_made {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {h : sockets.UdpHandle} {slot : Usize}
    {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (fictionet_layer_udp.Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row) (rooms : UdpRoomsMade udp before) :
    UdpRoomsMade udp after := by
  refine rooms.carried fun new i found read here stands => ?_
  obtain rfl := Library.ok_inj (closed.entriesAfter.symm.trans read)
  have value : (entries.set_opt slot (some (udpEntryAfterClose entry row))).val =
      entries.val.set slot.val (udpEntryAfterClose entry row) := by
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]
  rw [value] at here
  have selected : entries.val[slot.val]? = some entry := by rw [← slice_getElem?_eq_val]; exact closed.selected
  by_cases same_ : slot.val = i.val
  · rw [← same_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1] at here
    obtain rfl := Option.some.inj here
    exact absurd (by simp only [udpEntryAfterClose, udpClosingEntry, sockets.udp.Pending.NONE]) stands
  · rw [List.getElem?_set_ne same_] at here
    refine ⟨entries, found, closed.priorEntries, here, rfl, fun old at_ _ => ⟨old, ?_, .refl old⟩⟩
    have apart : i ≠ slot := fun eq => same_ (by rw [eq])
    rw [closed.rows i, ite_eq_right apart]; exact at_

#print axioms UdpRoomsMade.sameEntries
#print axioms UdpRoomsMade.entryWritten

end StackGlue.Poll
