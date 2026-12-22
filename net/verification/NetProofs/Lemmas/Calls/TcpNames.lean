import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollNetTraceProfile
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable

/-! # The TCP row a handle names

`TcpNames table h`: `h` finds the row of its number in `table`, and that row is in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- `h` has a tag, and the table answers its lookup with the row of its number, which is in use. -/
structure TcpNames {p : PublicProfile} (table : p.TcpTable) (h : sockets.TcpHandle) : Prop where
  tag : h.tag ≠ 0#u64
  found : sockets.tcp.TcpSockets.row_of p.tcp table h = ok (.Ok (UScalar.cast .Usize h.row))
  used : ∃ entries e, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries ∧
    entries[UScalar.cast .Usize h.row]? = some e ∧ e.state = .Named

/-- The entry a handle names has the handle's tag. -/
private theorem TcpNames.entry {p : PublicProfile} {table : p.TcpTable} {h : sockets.TcpHandle}
    (names : TcpNames table h) : ∃ entries e,
      p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries ∧
      entries[UScalar.cast .Usize h.row]? = some e ∧ e.state = .Named ∧ e.tag = h.tag := by
  obtain ⟨entries, e, read, here, state⟩ := names.used
  obtain ⟨_, _, read', _, here', same⟩ := tcpSockets_row_of_ok_iff.mp names.found
  cases Library.ok_inj (read.symm.trans read')
  cases here.symm.trans here'
  exact ⟨entries, e, read, here, state, same⟩

/-- An entry in use under the handle's tag is one the handle names. -/
private theorem TcpNames.of_entry {p : PublicProfile} {table : p.TcpTable} {h : sockets.TcpHandle} {entries e}
    (tag : h.tag ≠ 0#u64)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries)
    (here : entries[UScalar.cast .Usize h.row]? = some e) (state : e.state = .Named) (same : e.tag = h.tag) :
    TcpNames table h where
  tag
  found := tcpSockets_row_of_ok_iff.mpr ⟨entries, e, read, rfl, here, same⟩
  used := ⟨entries, e, read, here, state⟩

/-- A call that keeps the tags of the table keeps what a handle names. -/
theorem TcpNames.kept {p : PublicProfile} {before after : p.TcpTable} {h : sockets.TcpHandle}
    (names : TcpNames before h) (kept : TcpTagsKept p.tcp before after) : TcpNames after h := by
  obtain ⟨entries, e, read, here, state, same⟩ := names.entry
  obtain ⟨final, finalRead, length, each⟩ := kept entries read
  have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries _).symm.trans here)).1
  have inside : (UScalar.cast .Usize h.row : Usize).val < final.val.length := by
    have : final.val.length = entries.val.length := length
    omega
  have now := (slice_getElem?_eq_val final _).trans (List.getElem?_eq_getElem inside)
  obtain ⟨tags, named⟩ := each _ _ _ here now
  exact .of_entry names.tag finalRead now (by_contra fun other => named other state) (tags.trans same)

/-- The call took the row of `h`: it was free, and `h` names it now. No handle that named a row
named this one, and each names its own still. -/
structure TcpOpened {p : PublicProfile} (before after : p.TcpTable) (h : sockets.TcpHandle) : Prop where
  free : ∃ entries e, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok entries ∧
    entries[UScalar.cast .Usize h.row]? = some e ∧ e.state = .Free
  names : TcpNames after h
  others : ∀ other, TcpNames before other → h.row ≠ other.row ∧ TcpNames after other

/-- A row taken and then changed only by calls that keep the tags is opened. -/
theorem TcpOpened.of_taken {p : PublicProfile} {before taken after : p.TcpTable} {h : sockets.TcpHandle}
    {entries final old generation} (row : TcpRowTaken p.tcp before taken h entries final old generation)
    (kept : TcpTagsKept p.tcp taken after) : TcpOpened before after h where
  free := ⟨entries, old, row.read, row.was, row.free⟩
  names := (TcpNames.of_entry row.tag row.left row.now rfl rfl).kept kept
  others other names := by
    obtain ⟨_, e, read, here, state, same⟩ := names.entry
    cases Library.ok_inj (row.read.symm.trans read)
    have apart : (UScalar.cast .Usize other.row : Usize) ≠ UScalar.cast .Usize h.row := by
      intro eq
      rw [eq, row.was] at here
      cases here
      rw [row.free] at state
      cases state
    exact ⟨fun eq => apart (by rw [eq]),
      (TcpNames.of_entry names.tag row.left ((row.others _ apart).trans here) state same).kept kept⟩

end NetCalls
