import StackProofs.Top.Glue.PollPublicUdpLifecycleSettled

/-! # What one accepted UDP close returns

One statement for both native results: the row keeps its queued datagrams and
its entry becomes Leaving, or the queue was empty and the entry becomes Free. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The row after an accepted close. Its send queue and wait are those it had.
An empty queue also loses its deferral. -/
def udpRowAfterClose (row : Socket U P) : Socket U P :=
  if row.tx.len = 0#usize then { UdpQueue.closed row with deferred := false } else UdpQueue.closed row

/-- The entry after an accepted close: Free once nothing is queued, Leaving
while something is. -/
def udpEntryAfterClose (entry : sockets.UdpEntry) (row : Option (Socket U P)) : sockets.UdpEntry :=
  { udpClosingEntry entry with state := if udpReclaimLength row = 0#usize then .Free else .Leaving }

/-- An accepted native close of the row `slot` that `h` named: every field it
writes, and every read that stays. -/
structure UdpCloseOutcome (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks)
    (h : sockets.UdpHandle) (slot : Usize) (entries : Slice sockets.UdpEntry) (entry : sockets.UdpEntry)
    (row : Option (Socket U P)) : Prop where
  lookup : sockets.udp.UdpSockets.row_of udp before h = ok (.Ok slot)
  priorEntries : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries
  selected : entries[slot]? = some entry
  named : entry.state = .Named
  priorRow : (udpRowsOf udp).row before.udp.rows slot = ok row
  fields : after = { before with
    udp := { before.udp with rows := after.udp.rows }, entries := after.entries, count := after.count }
  entriesAfter : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries =
    ok (entries.set_opt slot (some (udpEntryAfterClose entry row)))
  count : after.count = if udpReclaimLength row = 0#usize
    then core.num.Usize.saturating_sub before.count 1#usize else before.count
  rowCount : (udpRowsOf udp).count after.udp.rows = (udpRowsOf udp).count before.udp.rows
  rows : ∀ i, (udpRowsOf udp).row after.udp.rows i =
    if i = slot then ok (row.map udpRowAfterClose) else (udpRowsOf udp).row before.udp.rows i
  stale : sockets.udp.UdpSockets.row_of udp after h = ok (.Err ())

private theorem slice_set_opt_twice {α : Type} (s : Slice α) (i : Usize) (x y : α) :
    (s.set_opt i (some x)).set_opt i (some y) = s.set_opt i (some y) := by
  apply Slice.ext
  simp only [Slice.set_opt_val_eq, list_set_opt_some, List.set_set]

private theorem reclaimLength_closed (row : Option (Socket U P)) :
    udpReclaimLength (row.map UdpQueue.closed) = udpReclaimLength row := by
  cases row <;> rfl

/-- Every return of the native close on a table that keeps the occupied
invariant: the handle is refused and nothing is written, or the close is the
outcome above. -/
theorem udpSockets_close_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {capacity : Usize} {h : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : h.tag ≠ 0#u64)
    (run : sockets.udp_calls.UdpSockets.close udp before h = ok (answer, after)) :
    UdpSocketOccupiedTable udp after capacity ∧
      match answer with
      | .Err _ => sockets.udp.UdpSockets.row_of udp before h = ok (core.result.Result.Err ()) ∧ after = before
      | .Ok _ => ∃ slot entries entry row, UdpCloseOutcome udp before after h slot entries entry row := by
  obtain ⟨native, final⟩ := udpSockets_close_native_exact rows entriesLaw table minted run
  have fields := native.facade_fields
  refine ⟨final, ?_⟩
  cases native with
  | refused lookup same => exact ⟨lookup, same⟩
  | @closed mid slot entries entry row lookup named _ selected marked reclaimed stale =>
      have midCount := congrArg sockets.udp.UdpSockets.count marked.fields
      cases reclaimed with
      | kept reason same =>
          have busy : udpReclaimLength row ≠ 0#usize := by
            rcases reason with other | used
            · exact (other rfl).elim
            · rw [reclaimLength_closed] at used
              intro empty
              rw [empty] at used
              exact lt_irrefl _ used
          subst after
          refine ⟨slot, entries, entry, row, lookup, marked.priorEntries, selected, named, marked.priorRow, fields,
            ?_, ?_, marked.rowCount, fun i => ?_, stale⟩
          · rw [marked.entriesRead, udpEntryAfterClose, ite_eq_right busy]
            rfl
          · rw [ite_eq_right busy]
            exact midCount
          · rw [marked.rows]
            congr 2
            cases row with
            | none => rfl
            | some sock =>
                change _ = some (udpRowAfterClose sock)
                rw [udpRowAfterClose, ite_eq_right (show sock.tx.len ≠ 0#usize from busy)]
                rfl
      | freed _ empty shape freedRead freedCount freedRows =>
          rw [reclaimLength_closed] at empty
          have count := congrArg sockets.udp.UdpSockets.count shape
          refine ⟨slot, entries, entry, row, lookup, marked.priorEntries, selected, named, marked.priorRow, fields,
            ?_, ?_, freedCount.trans marked.rowCount, fun i => ?_, stale⟩
          · rw [freedRead, slice_set_opt_twice, udpEntryAfterClose, ite_eq_left empty]
          · rw [ite_eq_left empty, count]
            exact congrArg (core.num.Usize.saturating_sub · 1#usize) midCount
          · rw [freedRows]
            by_cases same : i = slot
            · rw [ite_eq_left same, ite_eq_left same]
              cases row with
              | none => rfl
              | some sock =>
                  change _ = ok (some (udpRowAfterClose sock))
                  rw [udpRowAfterClose, ite_eq_left (show sock.tx.len = 0#usize from empty)]
                  rfl
            · rw [ite_eq_right same, ite_eq_right same, marked.rows, ite_eq_right same]

/-- A settled close keeps the older table invariant, which has no Leaving entry. -/
theorem UdpCloseOutcome.settled_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {slot capacity : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row)
    (table : UdpSocketOccupiedTable udp after capacity) (inv : UdpSocketTableInv udp before)
    (settled : udpReclaimLength row = 0#usize) : UdpSocketTableInv udp after := by
  refine table.to_legacy fun out read e member => ?_
  obtain rfl := Library.ok_inj (closed.entriesAfter.symm.trans read)
  rw [Slice.set_opt_val_eq, list_set_opt_some] at member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact inv.without_leaving entries closed.priorEntries e old
  · simp only [udpEntryAfterClose, settled, ↓reduceIte]
    intro impossible
    cases impossible

/-- A close with a datagram queued returns a Leaving entry, so the older table
invariant is false there. -/
theorem UdpCloseOutcome.busy_not_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row)
    (busy : udpReclaimLength row ≠ 0#usize) : ¬ UdpSocketTableInv udp after := by
  intro inv
  have bound := (List.getElem?_eq_some_iff.mp
    ((slice_getElem?_eq_val entries slot).symm ▸ closed.selected)).1
  refine inv.without_leaving _ closed.entriesAfter (udpEntryAfterClose entry row)
    (List.mem_of_getElem? ((slice_getElem?_eq_val _ slot).symm ▸
      slice_set_opt_some_getElem?_self entries slot _ bound)) ?_
  simp only [udpEntryAfterClose, busy, ↓reduceIte]

/-- A populated row after the close had the same send queue, wait and place before it. -/
theorem UdpCloseOutcome.transmit_before
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {h : sockets.UdpHandle}
    {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row) {i : Usize} {landed : Socket U P}
    (read : (udpRowsOf udp).row after.udp.rows i = ok (some landed)) :
    ∃ old, (udpRowsOf udp).row before.udp.rows i = ok (some old) ∧
      landed.tx = old.tx ∧ landed.wait_v6 = old.wait_v6 := by
  rw [closed.rows] at read
  by_cases same : i = slot
  · subst i
    rw [ite_eq_left rfl] at read
    cases row with
    | none => cases Library.ok_inj read
    | some old =>
        obtain rfl := Option.some.inj (Library.ok_inj read)
        refine ⟨old, closed.priorRow, ?_⟩
        unfold udpRowAfterClose
        split <;> exact ⟨rfl, rfl⟩
  · rw [ite_eq_right same] at read
    exact ⟨landed, read, rfl, rfl⟩

#print axioms udpSockets_close_outcome
#print axioms UdpCloseOutcome.settled_tableInv
#print axioms UdpCloseOutcome.busy_not_tableInv
#print axioms UdpCloseOutcome.transmit_before

end StackGlue.Poll
