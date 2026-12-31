import StackProofs.Effect.Sockets.UdpQueuesFound
import StackProofs.Lemmas.OwnedSocketSetNew
import StackProofs.Top.Glue.PollPublicUdpTableAdd

/-! # Why `add_udp` found no row

A row that does not suit a new socket was taken before the call, or its queues are smaller than asked for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect UdpLayerTop
open UdpLayerSim (SameMemory)
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `add_udp` can give out no handle for `slot`: a socket has its entry, or datagrams wait in its send queue, or it was
given out as often as a generation counts. -/
def UdpSlotTaken (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) (slot : Usize) : Prop :=
  ∃ entries entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries ∧
    entries[slot]? = some entry ∧ (entry.state = .Named ∨
      (∃ row, (udpRowsOf udp).row table.udp.rows slot = ok (some row) ∧ row.tx.len ≠ 0#usize) ∨
      ¬ entry.generation < core.num.U32.MAX)

/-- A socket that has something to send was not touched. -/
private theorem busy_same {row next : Socket U P} (reused : UdpRowReused udp row next) (busy : next.tx.len ≠ 0#usize) :
    row = next := by
  cases reused with
  | same => rfl
  | settled idle => exact absurd idle busy
  | refit _ _ refit => exact absurd refit.off.2 busy

/-- A row that is not free after the sweep was taken before it. -/
private theorem taken_of_not_free {before swept : UdpSocks} {capacity slot : Usize} (rows : RowsLawful (udpRowsOf udp))
    (table : UdpSocketOccupiedTable udp before capacity) (inside : slot.val < capacity.val)
    (reused : UdpTableReused udp before swept) (waits : UdpLeavingWaits udp swept slot)
    (free : sockets.udp.UdpSockets.free udp swept slot ≠ ok true) : UdpSlotTaken udp before slot := by
  obtain ⟨old, read, length, -⟩ := table.backing
  obtain ⟨new, now, each⟩ := reused.entries old read
  obtain ⟨yes, asked, is⟩ := udpSockets_free_iff (at_ := slot) now
  have unfree : ¬ ∃ e, new[slot]? = some e ∧ e.state = .Free ∧ e.generation < core.num.U32.MAX := fun has =>
    free (is.mpr has ▸ asked)
  obtain ⟨entry, was⟩ : ∃ entry, old.val[slot.val]? = some entry :=
    ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq inside length.symm)⟩
  have freed := each slot.val
  rw [was] at freed
  refine ⟨old, _, read, was, ?_⟩
  generalize there : new.val[slot.val]? = seen at freed
  have there : new[slot]? = seen := there
  cases freed with
  | left => exact .inr (.inr fun spare => unfree ⟨_, there, rfl, spare⟩)
  | same =>
    cases state : entry.state with
    | Named => exact .inl rfl
    | Free => exact .inr (.inr fun spare => unfree ⟨_, there, state, spare⟩)
    | Leaving =>
      obtain ⟨next, read, busy⟩ := waits _ _ now there state
      rcases reused.back rows read with ⟨row, was, one⟩ | ⟨-, bare⟩
      · exact .inr (.inl ⟨row, was, busy_same one busy ▸ busy⟩)
      · obtain ⟨_, _, unbound⟩ := bare
        exact absurd (congrArg (·.tx.len) unbound.unbound) busy

/-- A table that did not grow asked the storage for one place more, or no handle could name it. -/
theorem udpSockets_grow_refused {before after : UdpSocks} (ran : sockets.udp.UdpSockets.grow udp before = ok (false, after)) :
    udp.grow before.udp.rows before.entries = ok (false, after.udp.rows, after.entries) ∨
      after = before ∧ ∃ rows, (udpRowsOf udp).count before.udp.rows = ok rows ∧ U32.max < rows.val := by
  unfold sockets.udp.UdpSockets.grow at ran
  obtain ⟨rows, counted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, named, fits⟩ := row_u32_answers rows
  rw [named, Std.bind_ok] at ran
  dsimp only at ran
  split at ran
  · obtain ⟨⟨_, _, _⟩, asked, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl asked
  · next none_ => exact .inr ⟨(Library.ok_pair_inj ran).2.symm, rows, counted, Nat.lt_of_not_le (mt fits.mpr none_)⟩

variable (layer : UdpStorageLaws (udpMemOf udp)) (memory : UdpMemoryLaws udp)
  (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
include layer memory entriesLaw

/-- **A row that did not suit.** Rows that take their queues at an open are asked for none. -/
theorem _root_.StackEffect.UdpSwept.unsuited {before swept : UdpSocks} {capacity slot : Usize} {sizes least : QueueSizes}
    (sweep : UdpSwept udp before swept) (table : UdpSocketOccupiedTable udp before capacity) (inside : slot.val < capacity.val)
    (none_ : ∀ held, ¬ UdpRowSuits udp swept least slot held) (asks : udp.AT_OPEN = ok true → least = .NONE)
    (has : Udp.queue_sizes (udpMemOf udp) before.udp slot = ok (some sizes))
    (short : sizes.payload_bytes.val < Usize.max) : UdpSlotTaken udp before slot ∨
      ¬ (least.entries.val ≤ sizes.entries.val ∧ least.payload_bytes.val ≤ sizes.payload_bytes.val) := by
  obtain ⟨-, reused, occupied, waits⟩ := sweep.table layer entriesLaw memory table
  have most : (core.num.Usize.MAX).val = Usize.max := by scalar_tac
  by_cases free : sockets.udp.UdpSockets.free udp swept slot = ok true
  · refine .inr fun ⟨places, octets⟩ => ?_
    obtain ⟨row, read, -⟩ := udpQueueSizes_iff.mp has
    obtain ⟨next, now, -⟩ := reused.some_ slot row read
    rcases sweep.left layer memory entriesLaw slot next now nofun with ⟨_, was, same_⟩ | ⟨gives, bare⟩
    · exact none_ sizes ⟨⟨_, occupied.rowCount, inside⟩, free, same_.queue_sizes was now has, places, octets, .inl (most ▸ short)⟩
    · obtain rfl := asks gives
      exact none_ .NONE ⟨⟨_, occupied.rowCount, inside⟩, free, bare.read now, le_rfl, le_rfl,
        .inl (by simp only [QueueSizes.NONE]; scalar_tac)⟩
  · exact .inl (taken_of_not_free layer.rows table inside reused (waits slot) free)


end StackGlue.Poll
