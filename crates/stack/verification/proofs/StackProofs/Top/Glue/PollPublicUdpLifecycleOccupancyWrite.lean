import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A single actual native entry/row write preserves the backing invariant
when the returned entry satisfies the rule for its real state. Other slots
use the real readback frame and retain all established state facts. -/
theorem UdpSocketOccupiedTable.write_slot
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {capacity slot : Usize}
    {entries : Slice sockets.UdpEntry} {entry landed : sockets.UdpEntry}
    (table : UdpSocketOccupiedTable udp before capacity)
    (entriesRead : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (entryRead : entries[slot]? = some entry)
    (readAfter : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries =
      ok (entries.set_opt slot (some landed)))
    (sameRows : (udpRowsOf udp).count after.udp.rows = (udpRowsOf udp).count before.udp.rows)
    (otherRows : ∀ i, i ≠ slot → (udpRowsOf udp).row after.udp.rows i = (udpRowsOf udp).row before.udp.rows i)
    (set : after.set = before.set)
    (count : after.count.val =
      before.count.val - (if udpEntryOccupied entry then 1 else 0) + (if udpEntryOccupied landed then 1 else 0))
    (leaving : after.leaving.val =
      before.leaving.val - (if udpEntryLeaving entry then 1 else 0) + (if udpEntryLeaving landed then 1 else 0))
    (unbound : landed.state ≠ .Named →
      ∀ sock, (udpRowsOf udp).row after.udp.rows slot = ok (some sock) → sock.port = 0#u16)
    (atSlot : match landed.state with
      | .Named => landed.generation ≠ 0#u32 ∧
          sockets.tag_of after.set landed.generation = ok landed.tag ∧ landed.tag ≠ 0#u64
      | .Free => landed.tag = 0#u64 ∧
          ∀ sock, (udpRowsOf udp).row after.udp.rows slot = ok (some sock) → sock.tx.len = 0#usize
      | .Leaving => landed.generation ≠ 0#u32 ∧ landed.tag = 0#u64 ∧ landed.error = none ∧ landed.pending = sockets.udp.Pending.NONE) :
    UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨original, originalRead, originalLength, originalCount, facts⟩ := table.backing
  obtain rfl := Library.ok_inj (originalRead.symm.trans entriesRead)
  obtain ⟨inside, get⟩ := List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val original slot).symm ▸ entryRead)
  refine ⟨sameRows.trans table.rowCount, ⟨original.set_opt slot (some landed), readAfter, ?_, ?_, ?_⟩,
    table.few, fun entries read => ?_, fun entries read i e found unnamed sock row => ?_⟩
  · simpa only [Slice.length, Slice.set_opt_val_eq, list_set_opt_some, List.length_set] using originalLength
  · rw [Slice.set_opt_val_eq, list_set_opt_some, udpOccupiedCount_set _ _ _ inside, get, ← originalCount]
    exact count
  · intro i e bound found
    by_cases same : i = slot
    · subst i
      obtain rfl := Option.some.inj (found.symm.trans (slice_set_opt_some_getElem?_self original slot landed inside))
      exact atSlot
    · rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm same)] at found
      have earlier := facts i e bound found
      cases state : e.state <;> rw [state] at earlier
      case Named =>
        rw [set]
        exact earlier
      case Leaving => exact earlier
      case Free =>
        exact ⟨earlier.1, fun sock row => earlier.2 sock ((otherRows i same).symm.trans row)⟩
  · obtain rfl := Library.ok_inj (readAfter.symm.trans read)
    rw [Slice.set_opt_val_eq, list_set_opt_some, List.countP_set inside, get, ← table.leaving _ originalRead]
    exact leaving
  · obtain rfl := Library.ok_inj (readAfter.symm.trans read)
    by_cases same : i = slot
    · subst i
      obtain rfl := Option.some.inj (found.symm.trans (slice_set_opt_some_getElem?_self original slot landed inside))
      exact unbound unnamed sock row
    · rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm same)] at found
      exact table.unbound _ originalRead i e found unnamed sock ((otherRows i same).symm.trans row)

#print axioms UdpSocketOccupiedTable.write_slot

end StackGlue.Poll
