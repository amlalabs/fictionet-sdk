import StackProofs.Top.Glue.PollPublicTcpReportReadsState

/-! # The native results of `take_icmp_error` and `take_abandoned`

Each call on each table returns, with the answer and the table that
`TcpIcmpErrorRead` and `TcpAbandonedRead` describe. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- Which handles are refused: the row is past the end of the table, or its entry
has another tag. -/
theorem tcpSockets_row_of_err_iff {table : TcpSocks} {handle : sockets.TcpHandle} :
    sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ()) ↔
      ∃ entries, (EntriesRef).as_ref table.entries = ok entries ∧
        ∀ entry, entries[UScalar.cast .Usize handle.row]? = some entry → entry.tag ≠ handle.tag := by
  constructor
  · intro refused
    have run := refused
    unfold sockets.tcp.TcpSockets.row_of at run
    simp only [lift, Std.bind_ok] at run
    obtain ⟨entries, read, _⟩ := Library.bind_ok_inv run
    refine ⟨entries, read, fun entry at_ tag => ?_⟩
    have selected := tcpSockets_row_of_ok_iff.mpr ⟨entries, entry, read, rfl, at_, tag⟩
    cases Library.ok_inj (refused.symm.trans selected)
  · rintro ⟨entries, read, other⟩
    exact tcpSockets_row_of_err_of_ne read other

/-- Every lookup on lawful storage refuses the handle or selects its entry. -/
theorem tcpEntryAt_or_refused (law : SliceLawful EntriesRef EntriesMut) (table : TcpSocks)
    (handle : sockets.TcpHandle) :
    sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ()) ∨
      ∃ slot entry, TcpEntryAt tcp table handle slot entry := by
  obtain ⟨entries, _, read, _, _⟩ := law table.entries
  by_cases found : ∃ entry, entries[UScalar.cast .Usize handle.row]? = some entry ∧ entry.tag = handle.tag
  · obtain ⟨entry, at_, tag⟩ := found
    exact .inr ⟨_, entry, tcpSockets_row_of_ok_iff.mpr ⟨entries, entry, read, rfl, at_, tag⟩,
      u32_cast_usize_val _, ⟨entries, read, at_⟩, tag⟩
  · exact .inl (tcpSockets_row_of_err_of_ne read fun entry at_ tag => found ⟨entry, at_, tag⟩)

/-- Every native write over a selected entry: the slice and its write-back that
`as_mut` gives, the entry read in it, and the table left. -/
theorem tcpEntry_write (law : SliceLawful EntriesRef EntriesMut) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (selected : TcpEntryAt tcp table handle slot entry) (next : sockets.TcpEntry) :
    ∃ entries back, (EntriesMut).as_mut table.entries = ok (entries, back) ∧ entries[slot]? = some entry ∧
      TcpEntryWritten tcp table { table with entries := back (entries.set_opt slot (some next)) } slot entry next := by
  obtain ⟨entries, read, at_⟩ := selected.read
  obtain ⟨_, back, read', write, kept⟩ := law table.entries
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have value : (entries.set_opt slot (some next)).val = entries.val.set slot.val next := by
    rw [Slice.set_opt_val_eq, list_set_opt_some]
  exact ⟨entries, back, write, at_, rfl, ⟨entries, back, write, rfl⟩, entries, _, read,
    kept _ (by simp [Slice.length, value]), at_, value⟩

/-- A selected entry's message is the answer, whatever it is, and the field is cleared. -/
theorem tcpSockets_take_icmp_error_at (law : SliceLawful EntriesRef EntriesMut) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (selected : TcpEntryAt tcp table handle slot entry) :
    ∃ after, sockets.tcp_calls.TcpSockets.take_icmp_error tcp table handle = ok (.Ok entry.icmp, after) ∧
      TcpEntryWritten tcp table after slot entry { entry with icmp := none } := by
  obtain ⟨entries, back, write, read, wrote⟩ := tcpEntry_write law selected { entry with icmp := none }
  refine ⟨{ table with entries := back (entries.set_opt slot (some { entry with icmp := none })) }, ?_, wrote⟩
  unfold sockets.tcp_calls.TcpSockets.take_icmp_error
  simp only [selected.selected, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, write,
    uncurry_apply_pair, core.slice.Slice.get_mut, read, core.option.Option.take]

/-- A selected entry's count is the answer, whatever it is, and the field is zeroed. -/
theorem tcpSockets_take_abandoned_at (law : SliceLawful EntriesRef EntriesMut) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (selected : TcpEntryAt tcp table handle slot entry) :
    ∃ after, sockets.tcp_calls.TcpSockets.take_abandoned tcp table handle = ok (.Ok entry.abandoned, after) ∧
      TcpEntryWritten tcp table after slot entry { entry with abandoned := 0#u64 } := by
  obtain ⟨entries, back, write, read, wrote⟩ := tcpEntry_write law selected { entry with abandoned := 0#u64 }
  refine ⟨{ table with entries := back (entries.set_opt slot (some { entry with abandoned := 0#u64 })) }, ?_, wrote⟩
  unfold sockets.tcp_calls.TcpSockets.take_abandoned
  simp only [selected.selected, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, write,
    uncurry_apply_pair, core.slice.Slice.get_mut, read]

/-- A refused handle returns the same table. -/
theorem tcpSockets_take_icmp_error_refused {table : TcpSocks} {handle : sockets.TcpHandle}
    (refused : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
    sockets.tcp_calls.TcpSockets.take_icmp_error tcp table handle = ok (.Err (), table) := by
  unfold sockets.tcp_calls.TcpSockets.take_icmp_error
  simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- A refused handle returns the same table. -/
theorem tcpSockets_take_abandoned_refused {table : TcpSocks} {handle : sockets.TcpHandle}
    (refused : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
    sockets.tcp_calls.TcpSockets.take_abandoned tcp table handle = ok (.Err (), table) := by
  unfold sockets.tcp_calls.TcpSockets.take_abandoned
  simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- `take_icmp_error` returns on every table and handle. -/
theorem tcpSockets_take_icmp_error_returns (law : SliceLawful EntriesRef EntriesMut) (table : TcpSocks)
    (handle : sockets.TcpHandle) :
    ∃ answer after, sockets.tcp_calls.TcpSockets.take_icmp_error tcp table handle = ok (answer, after) ∧
      TcpIcmpErrorRead tcp table handle answer after := by
  rcases tcpEntryAt_or_refused law table handle with refused | ⟨slot, entry, selected⟩
  · exact ⟨_, _, tcpSockets_take_icmp_error_refused refused, .invalid refused⟩
  · obtain ⟨after, ran, written⟩ := tcpSockets_take_icmp_error_at law selected
    refine ⟨_, after, ran, ?_⟩
    cases held : entry.icmp with
    | none =>
      have same : { entry with icmp := none } = entry := by rw [← held]
      exact .empty selected held (same ▸ written)
    | some message => exact .report selected held written

/-- `take_abandoned` returns on every table and handle. -/
theorem tcpSockets_take_abandoned_returns (law : SliceLawful EntriesRef EntriesMut) (table : TcpSocks)
    (handle : sockets.TcpHandle) :
    ∃ answer after, sockets.tcp_calls.TcpSockets.take_abandoned tcp table handle = ok (answer, after) ∧
      TcpAbandonedRead tcp table handle answer after := by
  rcases tcpEntryAt_or_refused law table handle with refused | ⟨slot, entry, selected⟩
  · exact ⟨_, _, tcpSockets_take_abandoned_refused refused, .invalid refused⟩
  · obtain ⟨after, ran, written⟩ := tcpSockets_take_abandoned_at law selected
    refine ⟨_, after, ran, ?_⟩
    by_cases held : entry.abandoned = 0#u64
    · have same : { entry with abandoned := 0#u64 } = entry := by rw [← held]
      rw [held]
      exact .zero selected held (same ▸ written)
    · exact .count selected rfl held written

/-- The same, from a literal call. -/
theorem TcpIcmpErrorRead.of_run (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {handle : sockets.TcpHandle} {answer}
    (ran : sockets.tcp_calls.TcpSockets.take_icmp_error tcp table handle = ok (answer, after)) :
    TcpIcmpErrorRead tcp table handle answer after := by
  obtain ⟨_, _, returned, read⟩ := tcpSockets_take_icmp_error_returns law table handle
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans returned)
  exact read

/-- The same, from a literal call. -/
theorem TcpAbandonedRead.of_run (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {handle : sockets.TcpHandle} {answer}
    (ran : sockets.tcp_calls.TcpSockets.take_abandoned tcp table handle = ok (answer, after)) :
    TcpAbandonedRead tcp table handle answer after := by
  obtain ⟨_, _, returned, read⟩ := tcpSockets_take_abandoned_returns law table handle
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans returned)
  exact read

end StackGlue.Poll
