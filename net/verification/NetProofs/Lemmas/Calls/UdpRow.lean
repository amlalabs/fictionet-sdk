import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls

/-! # A UDP row that a call turned

`UdpRowTurned use before after h`: the row of `h` was not in use, and is in `use` now, one generation
on. Every other row has the use and the generation it had, but that a closed socket's row may have
been freed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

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

/-- The row of `h`: it was `old`, not in use; it is `new` now, in `use`, its generation one higher.
`entries` and `final` are the whole tables, before and after. -/
structure UdpRowTurned (use : sockets.Use) {p : PublicProfile} (before after : p.UdpTable) (h : sockets.UdpHandle)
    (entries final : Slice sockets.UdpEntry) (old new : sockets.UdpEntry) : Prop where
  read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries
  left : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok final
  was : entries[UScalar.cast .Usize h.row]? = some old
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

/-- Telling the sockets the interface's addresses leaves every row its use and generation. -/
theorem sync_sockets_use {p : PublicProfile} {s : p.Iface} {ss after : p.Sockets} {entries}
    (run : iface.InterfaceOf.sync_sockets p.tcp p.udp s ss = ok after)
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss.udp.entries = ok entries) :
    ∃ final : Slice sockets.UdpEntry,
      p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.udp.entries = ok final ∧
      ∀ i : Usize, final[i]?.map udpUse = entries[i]?.map udpUse := by
  obtain ⟨final, left, length, each⟩ :=
    (public_sync_udp_aged p.storage.udpLayer p.storage.udpEntries run).entries entries read
  refine ⟨final, left, fun i => ?_⟩
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val]
  cases here : entries.val[i.val]? with
  | none =>
    have short : final.val.length ≤ i.val := by
      have : final.val.length = entries.val.length := length
      have := List.getElem?_eq_none_iff.mp here
      omega
    rw [List.getElem?_eq_none_iff.mpr short]
  | some e =>
    obtain ⟨e', now, aged⟩ := each i.val e here
    rw [now]
    rcases aged with rfl | ⟨_, _, rfl⟩ <;> rfl

/-- A call before that left every row its use and generation is not seen. -/
theorem UdpRowTurned.earlier {p : PublicProfile} {use : sockets.Use} {before synced after : p.UdpTable}
    {h : sockets.UdpHandle} {first entries final : Slice sockets.UdpEntry} {old new : sockets.UdpEntry}
    (turned : UdpRowTurned use synced after h entries final old new)
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok first)
    (same : ∀ i : Usize, entries[i]?.map udpUse = first[i]?.map udpUse) :
    ∃ was, UdpRowTurned use before after h first final was new := by
  have at_ := same (UScalar.cast .Usize h.row)
  rw [turned.was, Option.map_some, eq_comm, Option.map_eq_some_iff] at at_
  obtain ⟨was, here, eq⟩ := at_
  obtain ⟨state, more⟩ := Prod.mk.inj eq
  obtain ⟨generation, _⟩ := Prod.mk.inj more
  exact ⟨was,
    { turned with
      read
      was := here
      unnamed := fun named => turned.unnamed (state.symm.trans named)
      grown := by rw [turned.grown, ← generation]
      others := fun i other => UdpRowBeside.trans (.inl (same i)) (turned.others i other) }⟩

end NetCalls
