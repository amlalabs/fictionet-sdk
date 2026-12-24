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

/-- The entries as they were, and every row with its port, its address and its permission. -/
theorem UdpRoomsMade.sameEntries {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    (rooms : UdpRoomsMade udp before) (entries : after.entries = before.entries)
    (rows : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
      ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ next.port = row.port ∧
        next.address = row.address ∧ (row.bootstrap = .Acquiring → next.bootstrap = .Acquiring)) :
    UdpRoomsMade udp after :=
  rooms.carried fun new slot entry read here _ => ⟨new, entry, by rw [← entries]; exact read, here, rfl,
    fun row at_ _ => (rows slot row at_).imp fun _ kept => ⟨kept.1, kept.2.1, kept.2.2.1, fun _ => kept.2.2.2⟩⟩

/-- One entry written over one with the same reservation. -/
theorem UdpRoomsMade.entryWritten {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {at_ : Usize} {entry next : sockets.UdpEntry} (rooms : UdpRoomsMade udp before)
    (fields : after = { before with entries := after.entries })
    (written : UdpEntryWritten udp before.entries after.entries at_ entry next) (pending : next.pending = entry.pending) :
    UdpRoomsMade udp after := by
  obtain ⟨old, new, readOld, readNew, was, value⟩ := written
  refine rooms.carried fun new' slot entry' read here _ => ?_
  obtain rfl := Library.ok_inj (readNew.symm.trans read)
  have rows : ∀ pending row, (rowsOf udp).row before.udp.rows slot = ok (some row) → row.port ≠ 0#u16 →
      ∃ next, (rowsOf udp).row after.udp.rows slot = ok (some next) ∧ UdpRoomRowKept row next pending :=
    fun pending row at_ _ => ⟨row, by rw [fields]; exact at_, .refl row pending⟩
  rw [value] at here
  by_cases same_ : at_.val = slot.val
  · rw [← same_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at here
    obtain rfl := Option.some.inj here
    exact ⟨old, entry, readOld, by rw [← same_]; exact was, pending, rows _⟩
  · rw [List.getElem?_set_ne same_] at here
    exact ⟨old, entry', readOld, here, rfl, rows _⟩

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
    refine ⟨entries, found, closed.priorEntries, here, rfl, fun old at_ _ => ⟨old, ?_, .refl old _⟩⟩
    have apart : i ≠ slot := fun eq => same_ (by rw [eq])
    rw [closed.rows i, ite_eq_right apart]; exact at_

/-- The end takes the permission of one row and the marked place on it. Every place that
stands after it stood before. -/
theorem UdpEndCall.rooms_made {TM UM TE UE B G C O U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} (call : UdpEndCall udp before handle answer after)
    (rooms : UdpRoomsMade udp before.udp) : UdpRoomsMade udp after.udp := by
  have each : ∀ {slot entry}, UdpSplitEntryWritten udp before.udp.entries after.udp.entries slot entry
        (udpEntryEnded entry) →
      (∀ j row, (rowsOf udp).row before.udp.udp.rows j = ok (some row) →
        ∃ next, (rowsOf udp).row after.udp.udp.rows j = ok (some next) ∧ next.port = row.port ∧
          next.address = row.address ∧ (j ≠ slot → next.bootstrap = row.bootstrap)) →
      UdpRoomsMade udp after.udp := by
    intro slot entry wrote rows
    obtain ⟨old, new, readOld, readNew, was, is_⟩ := wrote
    refine rooms.carried fun new' j here read at_ stands => ?_
    obtain rfl := Library.ok_inj (readNew.symm.trans read)
    rw [is_] at at_
    by_cases same_ : slot.val = j.val
    · rw [← same_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at at_
      obtain rfl := Option.some.inj at_
      by_cases marked : entry.pending.bootstrap = true
      · exact absurd (by unfold udpEntryEnded; rw [ite_eq_left marked]) stands
      refine ⟨old, entry, readOld, by rw [← same_]; exact was, by unfold udpEntryEnded; rw [ite_eq_right marked],
        fun row at_ _ => ?_⟩
      obtain ⟨next, now, port, address, _⟩ := rows j row at_
      exact ⟨next, now, port, address, fun no => absurd no marked⟩
    · rw [List.getElem?_set_ne same_] at at_
      refine ⟨old, here, readOld, at_, rfl, fun row at_ _ => ?_⟩
      obtain ⟨next, now, port, address, held⟩ := rows j row at_
      exact ⟨next, now, port, address, fun _ => (held fun eq => same_ (by rw [eq])).trans⟩
  cases call with
  | invalidHandle => exact rooms
  | noRow _ _ wrote frame => exact each wrote fun j row read => ⟨row, by rw [frame]; exact read, rfl, rfl, fun _ => rfl⟩
  | @ended _ slot entry row _ rows wrote frame =>
    refine each wrote fun j old read => ?_
    by_cases here : j = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (rows.read.symm.trans read))
      exact ⟨_, rows.wrote, rfl, rfl, fun no => absurd rfl no⟩
    · exact ⟨old, (rows.other j here).trans read, rfl, rfl, fun _ => rfl⟩

#print axioms UdpRoomsMade.sameEntries
#print axioms UdpRoomsMade.entryWritten

end StackGlue.Poll
