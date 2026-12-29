import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpLookup

/-! # A UDP row that a call turned

`UdpRowTurned use before after h`: the row of `h` was not in use, and is in `use` now, one generation
on. Every other row has the use and the generation it had, but that a closed socket's row may have
been freed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- A handle finds the row of its number when the entry there has its tag. -/
theorem udp_row_found {p : PublicProfile} {table : p.UdpTable} {h : sockets.UdpHandle} {entries} {e : sockets.UdpEntry}
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries)
    (here : entries[UScalar.cast .Usize h.row]? = some e) (tag : e.tag = h.tag) :
    sockets.udp.UdpSockets.row_of p.udp table h = ok (.Ok (UScalar.cast .Usize h.row)) := by
  have same_row : (UScalar.cast .Usize h.row : Usize).val = h.row.val := U32.cast_Usize_val_eq _
  rw [slice_getElem?_eq_val, same_row] at here
  obtain ⟨_, read', stale | ⟨slot, _, found, same, _⟩⟩ := udpSockets_lookup p.storage.udpEntries table h
  · cases Library.ok_inj (read'.symm.trans read)
    exact absurd tag (stale.2 _ here)
  · rw [found, UScalar.eq_of_val_eq (same.trans same_row.symm)]

/-- Whether a row is free, named or leaving, its generation and its tag. -/
def udpUse (e : sockets.UdpEntry) : sockets.Use × U32 × U64 := (e.state, e.generation, e.tag)

/-- A row not touched: it has the use, generation and tag it had, or was a closed socket's and is free. -/
def UdpRowBeside (was now : Option sockets.UdpEntry) : Prop :=
  now.map udpUse = was.map udpUse ∨
    ∃ generation tag, was.map udpUse = some (.Leaving, generation, tag) ∧
      now.map udpUse = some (.Free, generation, tag)

theorem UdpRowBeside.trans {a b c : Option sockets.UdpEntry} (first : UdpRowBeside a b) (next : UdpRowBeside b c) :
    UdpRowBeside a c := by
  rcases first with same | ⟨generation, tag, was, now⟩
  · rw [UdpRowBeside, ← same]; exact next
  · rcases next with same | ⟨_, _, was', _⟩
    · exact .inr ⟨generation, tag, was, same.trans now⟩
    · rw [now] at was'; cases was'

/-- The row of `h`: it was `old`, not in use; it is `new` now, in `use`, its generation one higher. A row that the table
grew by was an empty one. `entries` and `final` are the whole tables, before and after. -/
structure UdpRowTurned (use : sockets.Use) {p : PublicProfile} (before after : p.UdpTable) (h : sockets.UdpHandle)
    (entries final : Slice sockets.UdpEntry) (old new : sockets.UdpEntry) : Prop where
  read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries
  left : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok final
  inside : (UScalar.cast .Usize h.row : Usize).val ≤ entries.val.length
  was : entries[UScalar.cast .Usize h.row]?.getD .EMPTY = old
  unnamed : old.state ≠ .Named
  now : final[UScalar.cast .Usize h.row]? = some new
  state : new.state = use
  grown : new.generation.val = old.generation.val + 1
  others : ∀ i : Usize, i ≠ UScalar.cast .Usize h.row → UdpRowBeside entries[i]? final[i]?

/-- `h` has a tag, and the table answers its lookup with the row of its number, which is in use. -/
structure UdpNames {p : PublicProfile} (table : p.UdpTable) (h : sockets.UdpHandle) : Prop where
  tag : h.tag ≠ 0#u64
  found : sockets.udp.UdpSockets.row_of p.udp table h = ok (.Ok (UScalar.cast .Usize h.row))
  used : ∃ entries e, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries ∧
    entries[UScalar.cast .Usize h.row]? = some e ∧ e.state = .Named

end NetCalls
