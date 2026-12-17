import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # The standing reservations across a call

A call keeps what they say when each one that stands after it stood before it, on a row
that keeps its port. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp

theorem UdpRoomsMade.carried {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    (rooms : UdpRoomsMade udp before)
    (kept : ∀ new (slot : Usize) entry, (entriesOf udp).as_ref after.entries = ok new → new.val[slot.val]? = some entry →
      entry.pending.len ≠ core.num.Usize.MAX →
      ∃ old was, (entriesOf udp).as_ref before.entries = ok old ∧ old.val[slot.val]? = some was ∧
        entry.pending = was.pending ∧
        ∀ row, (rowsOf udp).row before.udp.rows slot = ok (some row) →
          ∃ next, (rowsOf udp).row after.udp.rows slot = ok (some next) ∧ next.port = row.port) :
    UdpRoomsMade udp after := by
  intro new slot entry read here stands
  obtain ⟨old, was, readOld, there, same_, rows⟩ := kept new slot entry read here stands
  obtain ⟨row, at_, made, boots⟩ := rooms old slot was readOld there (by rw [← same_]; exact stands)
  obtain ⟨next, now, port⟩ := rows row at_
  exact ⟨next, now, by rw [same_]; exact ⟨by rw [port]; exact made.srcPort, made.dstPort, made.family, made.remote,
    made.check⟩, by rw [same_]; exact boots⟩

/-- The entries as they were, and every row with its port. -/
theorem UdpRoomsMade.sameEntries {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    (rooms : UdpRoomsMade udp before) (entries : after.entries = before.entries)
    (rows : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
      ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ next.port = row.port) : UdpRoomsMade udp after :=
  rooms.carried fun new slot entry read here _ => ⟨new, entry, by rw [← entries]; exact read, here, rfl, rows slot⟩

/-- One entry written over one with the same reservation. -/
theorem UdpRoomsMade.entryWritten {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {at_ : Usize} {entry next : sockets.UdpEntry} (rooms : UdpRoomsMade udp before)
    (fields : after = { before with entries := after.entries })
    (written : UdpEntryWritten udp before.entries after.entries at_ entry next) (pending : next.pending = entry.pending) :
    UdpRoomsMade udp after := by
  obtain ⟨old, new, readOld, readNew, was, value⟩ := written
  refine rooms.carried fun new' slot entry' read here _ => ?_
  obtain rfl := Library.ok_inj (readNew.symm.trans read)
  have rows : ∀ row, (rowsOf udp).row before.udp.rows slot = ok (some row) →
      ∃ next, (rowsOf udp).row after.udp.rows slot = ok (some next) ∧ next.port = row.port :=
    fun row at_ => ⟨row, by rw [fields]; exact at_, rfl⟩
  rw [value] at here
  by_cases same_ : at_.val = slot.val
  · rw [← same_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1] at here
    obtain rfl := Option.some.inj here
    exact ⟨old, entry, readOld, by rw [← same_]; exact was, pending, rows⟩
  · rw [List.getElem?_set_ne same_] at here
    exact ⟨old, entry', readOld, here, rfl, rows⟩

#print axioms UdpRoomsMade.sameEntries
#print axioms UdpRoomsMade.entryWritten

end StackGlue.Poll
