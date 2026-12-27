import StackProofs.Top.Glue.PollPublicTcpReportReads

/-! # The table after a read, and the read made again at once

`SliceMutId` is the storage law that writing back what was read changes nothing.
Both owned and borrowed storage have it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- Every other row holds the entry it held. -/
theorem TcpEntryWritten.other {before after : TcpSocks} {slot : Usize} {entry next : sockets.TcpEntry}
    (written : TcpEntryWritten tcp before after slot entry next) :
    ∃ old new, (EntriesRef).as_ref before.entries = ok old ∧ (EntriesRef).as_ref after.entries = ok new ∧
      new.length = old.length ∧ new[slot]? = some next ∧
      ∀ i : Usize, i ≠ slot → new[i]? = old[i]? := by
  obtain ⟨old, new, readOld, readNew, at_, value⟩ := written.table
  have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val old slot).symm.trans at_)).1
  refine ⟨old, new, readOld, readNew, by simp [Slice.length, value], ?_, fun i other => ?_⟩
  · rw [slice_getElem?_eq_val, value]
    exact List.getElem?_set_self inside
  · rw [slice_getElem?_eq_val, slice_getElem?_eq_val, value]
    exact List.getElem?_set_ne fun same => other (UScalar.eq_of_val_eq same.symm)

/-- A write that keeps the tag keeps every handle: each one is refused as before,
or selects the row it selected before. -/
theorem TcpEntryWritten.row_of {before after : TcpSocks} {slot : Usize} {entry next : sockets.TcpEntry}
    (written : TcpEntryWritten tcp before after slot entry next) (tag : next.tag = entry.tag)
    (handle : sockets.TcpHandle) :
    sockets.tcp.TcpSockets.row_of tcp after handle = sockets.tcp.TcpSockets.row_of tcp before handle := by
  obtain ⟨old, new, readOld, readNew, _, value⟩ := written.table
  obtain ⟨old', new', readOld', readNew', _, atNew, others⟩ := written.other
  obtain rfl := Library.ok_inj (readOld.symm.trans readOld')
  obtain rfl := Library.ok_inj (readNew.symm.trans readNew')
  obtain ⟨_, _, readAt, _, atOld, _⟩ := written.table
  obtain rfl := Library.ok_inj (readOld.symm.trans readAt)
  unfold sockets.tcp.TcpSockets.row_of
  simp only [lift, Std.bind_ok, readOld, readNew, core.slice.Slice.get]
  by_cases row : (UScalar.cast .Usize handle.row : Usize) = slot
  · simp only [row, atNew, atOld, tag]
  · simp only [others _ row]

/-- The handle selects the entry written. -/
theorem TcpEntryWritten.selects {before after : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry next : sockets.TcpEntry} (written : TcpEntryWritten tcp before after slot entry next)
    (selected : TcpEntryAt tcp before handle slot entry) (tag : next.tag = entry.tag) :
    TcpEntryAt tcp after handle slot next := by
  obtain ⟨_, new, _, readNew, _, atNew, _⟩ := written.other
  exact ⟨(written.row_of tag handle).trans selected.selected, selected.row, ⟨new, readNew, atNew⟩,
    tag.trans selected.tag⟩

/-- Writing an entry over itself leaves the table as it was. -/
theorem TcpEntryWritten.same (law : SliceLawful EntriesRef EntriesMut) (writeBack : SliceMutId EntriesMut)
    {before after : TcpSocks} {slot : Usize} {entry : sockets.TcpEntry}
    (written : TcpEntryWritten tcp before after slot entry entry) : after = before := by
  obtain ⟨entries, back, write, stored⟩ := written.storage
  obtain ⟨old, _, readOld, _, at_, _⟩ := written.table
  obtain ⟨_, _, read', write', _⟩ := law before.entries
  obtain rfl := Library.ok_inj (readOld.symm.trans read')
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (write.symm.trans write')
  have whole : entries.set_opt slot (some entry) = entries := by
    apply Slice.ext
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    obtain ⟨_, held⟩ := List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm.trans at_)
    rw [← held, List.set_getElem_self]
  rw [whole, writeBack _ _ _ write] at stored
  rw [written.frame, stored]

/-- The table after a read: the same one, or one entry written with its naming kept. -/
theorem TcpIcmpErrorRead.same_or_written {before after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (read : TcpIcmpErrorRead tcp before handle answer after) :
    after = before ∨ ∃ slot entry next, TcpEntryWritten tcp before after slot entry next ∧
      next.state = entry.state ∧ next.tag = entry.tag ∧ next.generation = entry.generation := by
  cases read with
  | invalid _ => exact .inl rfl
  | empty _ _ written => exact .inr ⟨_, _, _, written, rfl, rfl, rfl⟩
  | report _ _ written => exact .inr ⟨_, _, _, written, rfl, rfl, rfl⟩

/-- The table after a read: the same one, or one entry written with its naming kept. -/
theorem TcpAbandonedRead.same_or_written {before after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (read : TcpAbandonedRead tcp before handle answer after) :
    after = before ∨ ∃ slot entry next, TcpEntryWritten tcp before after slot entry next ∧
      next.state = entry.state ∧ next.tag = entry.tag ∧ next.generation = entry.generation := by
  cases read with
  | invalid _ => exact .inl rfl
  | zero _ _ written => exact .inr ⟨_, _, _, written, rfl, rfl, rfl⟩
  | count _ _ _ written => exact .inr ⟨_, _, _, written, rfl, rfl, rfl⟩

/-- A read that found nothing left the table as it was. -/
theorem TcpIcmpErrorRead.none_unchanged (law : SliceLawful EntriesRef EntriesMut)
    (writeBack : SliceMutId EntriesMut) {before after : TcpSocks} {handle : sockets.TcpHandle}
    (read : TcpIcmpErrorRead tcp before handle (.Ok none) after) : after = before := by
  cases read with
  | empty _ _ written => exact written.same law writeBack

/-- A read that found zero left the table as it was. -/
theorem TcpAbandonedRead.zero_unchanged (law : SliceLawful EntriesRef EntriesMut)
    (writeBack : SliceMutId EntriesMut) {before after : TcpSocks} {handle : sockets.TcpHandle}
    (read : TcpAbandonedRead tcp before handle (.Ok 0#u64) after) : after = before := by
  cases read with
  | zero _ _ written => exact written.same law writeBack
  | count _ _ owed _ => exact (owed rfl).elim

/-- The same read again, on the table the first one returned, finds nothing and
changes nothing. A refused handle is refused again. -/
theorem TcpIcmpErrorRead.again (law : SliceLawful EntriesRef EntriesMut) (writeBack : SliceMutId EntriesMut)
    {before after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (read : TcpIcmpErrorRead tcp before handle answer after) :
    sockets.tcp_calls.TcpSockets.take_icmp_error tcp after handle =
      ok (tcpReadAgain none answer, after) := by
  have again : ∀ {slot entry}, TcpEntryAt tcp after handle slot entry → entry.icmp = none →
      sockets.tcp_calls.TcpSockets.take_icmp_error tcp after handle = ok (.Ok none, after) := by
    intro slot entry selected held
    obtain ⟨last, ran, written⟩ := tcpSockets_take_icmp_error_at law selected
    have same : { entry with icmp := none } = entry := by rw [← held]
    rw [same] at written
    rw [ran, held, written.same law writeBack]
  cases read with
  | invalid refused => exact tcpSockets_take_icmp_error_refused refused
  | empty selected held written => exact again (written.selects selected rfl) held
  | report selected _ written => exact again (written.selects selected rfl) rfl

/-- The same read again, on the table the first one returned, finds zero and
changes nothing. A refused handle is refused again. -/
theorem TcpAbandonedRead.again (law : SliceLawful EntriesRef EntriesMut) (writeBack : SliceMutId EntriesMut)
    {before after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (read : TcpAbandonedRead tcp before handle answer after) :
    sockets.tcp_calls.TcpSockets.take_abandoned tcp after handle =
      ok (tcpReadAgain 0#u64 answer, after) := by
  have again : ∀ {slot entry}, TcpEntryAt tcp after handle slot entry → entry.abandoned = 0#u64 →
      sockets.tcp_calls.TcpSockets.take_abandoned tcp after handle = ok (.Ok 0#u64, after) := by
    intro slot entry selected held
    obtain ⟨last, ran, written⟩ := tcpSockets_take_abandoned_at law selected
    have same : { entry with abandoned := 0#u64 } = entry := by rw [← held]
    rw [same] at written
    rw [ran, held, written.same law writeBack]
  cases read with
  | invalid refused => exact tcpSockets_take_abandoned_refused refused
  | zero selected held written => exact again (written.selects selected rfl) held
  | count selected _ _ written => exact again (written.selects selected rfl) rfl

/-- After a write that keeps the tag, a handle is refused on both tables or
selects the same row on both. It selects the same entry on every row but the one
written. -/
theorem TcpEntryWritten.lookup (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks} {slot : Usize}
    {entry next : sockets.TcpEntry} (written : TcpEntryWritten tcp before after slot entry next)
    (tag : next.tag = entry.tag) (handle : sockets.TcpHandle) :
    (sockets.tcp.TcpSockets.row_of tcp before handle = ok (.Err ()) ∧
      sockets.tcp.TcpSockets.row_of tcp after handle = ok (.Err ())) ∨
    ∃ i old new, TcpEntryAt tcp before handle i old ∧ TcpEntryAt tcp after handle i new ∧
      (old = new ∨ old = entry ∧ new = next) := by
  rcases tcpEntryAt_or_refused law before handle with refused | ⟨i, old, selected⟩
  · exact .inl ⟨refused, (written.row_of tag handle).trans refused⟩
  · obtain ⟨entries, entries', read, read', _, atNew, others⟩ := written.other
    obtain ⟨_, readOld, atOld⟩ := selected.read
    obtain rfl := Library.ok_inj (read.symm.trans readOld)
    by_cases row : i = slot
    · subst row
      obtain ⟨_, _, read'', _, at_, _⟩ := written.table
      obtain rfl := Library.ok_inj (read.symm.trans read'')
      obtain rfl := Option.some.inj (atOld.symm.trans at_)
      exact .inr ⟨i, old, next, selected, written.selects selected tag, .inr ⟨rfl, rfl⟩⟩
    · exact .inr ⟨i, old, old, selected, ⟨(written.row_of tag handle).trans selected.selected, selected.row,
        ⟨entries', read', (others i row).trans atOld⟩, selected.tag⟩, .inl rfl⟩

/-- A write that keeps the tag and the count keeps every answer of `take_abandoned`. -/
theorem TcpEntryWritten.same_abandoned (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks}
    {slot : Usize} {entry next : sockets.TcpEntry} (written : TcpEntryWritten tcp before after slot entry next)
    (tag : next.tag = entry.tag) (same : next.abandoned = entry.abandoned) (handle : sockets.TcpHandle) :
    ∃ count last last',
      sockets.tcp_calls.TcpSockets.take_abandoned tcp before handle = ok (count, last) ∧
      sockets.tcp_calls.TcpSockets.take_abandoned tcp after handle = ok (count, last') := by
  rcases written.lookup law tag handle with ⟨refused, refused'⟩ | ⟨_, old, new, was, is, entries⟩
  · exact ⟨_, _, _, tcpSockets_take_abandoned_refused refused, tcpSockets_take_abandoned_refused refused'⟩
  · obtain ⟨last, ran, _⟩ := tcpSockets_take_abandoned_at law was
    obtain ⟨last', ran', _⟩ := tcpSockets_take_abandoned_at law is
    have count : new.abandoned = old.abandoned := by
      rcases entries with rfl | ⟨rfl, rfl⟩
      · rfl
      · exact same
    exact ⟨_, last, last', ran, count ▸ ran'⟩

/-- A write that keeps the tag and the message keeps every answer of `take_icmp_error`. -/
theorem TcpEntryWritten.same_icmp_error (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks}
    {slot : Usize} {entry next : sockets.TcpEntry} (written : TcpEntryWritten tcp before after slot entry next)
    (tag : next.tag = entry.tag) (same : next.icmp = entry.icmp) (handle : sockets.TcpHandle) :
    ∃ message last last',
      sockets.tcp_calls.TcpSockets.take_icmp_error tcp before handle = ok (message, last) ∧
      sockets.tcp_calls.TcpSockets.take_icmp_error tcp after handle = ok (message, last') := by
  rcases written.lookup law tag handle with ⟨refused, refused'⟩ | ⟨_, old, new, was, is, entries⟩
  · exact ⟨_, _, _, tcpSockets_take_icmp_error_refused refused, tcpSockets_take_icmp_error_refused refused'⟩
  · obtain ⟨last, ran, _⟩ := tcpSockets_take_icmp_error_at law was
    obtain ⟨last', ran', _⟩ := tcpSockets_take_icmp_error_at law is
    have message : new.icmp = old.icmp := by
      rcases entries with rfl | ⟨rfl, rfl⟩
      · rfl
      · exact same
    exact ⟨_, last, last', ran, message ▸ ran'⟩

/-- Reading the message leaves the count: the other read answers the same, for
every handle. -/
theorem TcpIcmpErrorRead.keeps_abandoned (law : SliceLawful EntriesRef EntriesMut)
    {before after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (read : TcpIcmpErrorRead tcp before handle answer after) (other : sockets.TcpHandle) :
    ∃ count next next',
      sockets.tcp_calls.TcpSockets.take_abandoned tcp before other = ok (count, next) ∧
      sockets.tcp_calls.TcpSockets.take_abandoned tcp after other = ok (count, next') := by
  cases read with
  | invalid _ =>
    obtain ⟨count, next, ran, _⟩ := tcpSockets_take_abandoned_returns law before other
    exact ⟨count, next, next, ran, ran⟩
  | empty _ _ written => exact written.same_abandoned law rfl rfl other
  | report _ _ written => exact written.same_abandoned law rfl rfl other

/-- Reading the count leaves the message: the other read answers the same, for
every handle. -/
theorem TcpAbandonedRead.keeps_icmp_error (law : SliceLawful EntriesRef EntriesMut)
    {before after : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (read : TcpAbandonedRead tcp before handle answer after) (other : sockets.TcpHandle) :
    ∃ message next next',
      sockets.tcp_calls.TcpSockets.take_icmp_error tcp before other = ok (message, next) ∧
      sockets.tcp_calls.TcpSockets.take_icmp_error tcp after other = ok (message, next') := by
  cases read with
  | invalid _ =>
    obtain ⟨message, next, ran, _⟩ := tcpSockets_take_icmp_error_returns law before other
    exact ⟨message, next, next, ran, ran⟩
  | zero _ _ written => exact written.same_icmp_error law rfl rfl other
  | count _ _ _ written => exact written.same_icmp_error law rfl rfl other

end StackGlue.Poll
