import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # Calls that write one UDP entry and nothing of the layer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- An entry written over one with the same state, handle and reservation, and no new
error report, keeps the table. -/
theorem UdpSocketOccupiedTable.settings {udp : sockets.UdpMemory UM UE U P Rows Addr} {us us' : UdpSocks}
    {capacity slot : Usize} {entry next : sockets.UdpEntry} (table : UdpSocketOccupiedTable udp us capacity)
    (fields : us' = { us with entries := us'.entries })
    (written : UdpEntryWritten udp us.entries us'.entries slot entry next) (state : next.state = entry.state)
    (generation : next.generation = entry.generation) (tag : next.tag = entry.tag)
    (pending : next.pending = entry.pending) (error : next.error = entry.error ∨ next.error = none) :
    UdpSocketOccupiedTable udp us' capacity := by
  obtain ⟨old, new, readOld, readNew, at_, value⟩ := written
  obtain ⟨entries, read, length, count, each⟩ := table.backing
  obtain rfl := Library.ok_inj (readOld.symm.trans read)
  obtain ⟨inside, got⟩ := List.getElem?_eq_some_iff.mp at_
  have occupied : udpEntryOccupied next = udpEntryOccupied entry := by simp only [udpEntryOccupied, state]
  have at' : ∀ i : Usize, new[i]? = new.val[i.val]? := fun i => slice_getElem?_eq_val new i
  rw [fields]
  refine ⟨table.rowCount, new, readNew, ?_, ?_, ?_⟩
  · rw [← length]; simp [Slice.length, value]
  · rw [value, udpOccupiedCount_set _ _ _ inside, got, occupied]
    show us.count.val = _
    have some_ : (if udpEntryOccupied entry = true then 1 else 0) ≤ udpOccupiedCount old.val := by
      split
      · rename_i yes
        exact List.countP_pos_iff.mpr ⟨entry, got ▸ List.getElem_mem inside, yes⟩
      · exact Nat.zero_le _
    omega
  · intro i found below here
    rw [at', value] at here
    by_cases same : i.val = slot.val
    · rw [same, List.getElem?_set_self inside] at here
      obtain rfl := Option.some.inj here
      have before := each i entry below (by rw [slice_getElem?_eq_val, same]; exact at_)
      rw [state, generation, tag, pending]
      cases was : entry.state <;> rw [was] at before
      · exact before
      · exact before
      · exact ⟨before.1, error.elim (·.trans before.2.1) id, before.2.2⟩
    · rw [List.getElem?_set_ne (Ne.symm same)] at here
      exact each i found below (by rw [slice_getElem?_eq_val]; exact here)

#print axioms UdpSocketOccupiedTable.settings

end StackGlue.Poll
