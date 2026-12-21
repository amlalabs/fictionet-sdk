import StackProofs.Top.Glue.PollPublicUdpSplitSendTable

/-! # The native results of `send_written`

Each literal call is one that `UdpSendWrittenCall` describes, so it never answers
`WouldBlock`: the queue is asked for the place twice, and answers the same. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

theorem udpSockets_send_written_call {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (answer, after)) :
    UdpSendWrittenCall udp before handle answer after := by
  unfold sockets.udp_calls.UdpSockets.send_written at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact .invalidHandle named
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, entriesBack, readEs, mutEs, keepEs⟩ := entriesLaw before.entries
    obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
    obtain ⟨es', readEs', at_⟩ := selected.read
    obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
    have here : es[slot]? = some entry := at_
    simp only [mutEs, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
    have entries := udpSplitEntryWritten_of_back readEs keepEs at_ (udpEntryReserved entry sockets.udp.Pending.NONE)
    by_cases spent : entry.pending.len = core.num.Usize.MAX
    · simp only [spent, ↓reduceIte] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact .noRoom selected spent entries rfl
    · simp only [spent, ↓reduceIte] at ran
      obtain ⟨queued, out, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
      rw [mutRow, Std.bind_ok] at ran
      simp only [uncurry_apply_pair] at ran
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        rw [storage.rows.2.2.2 _ _ _ mutRow]
        exact .noRow selected spent readRow entries rfl
      | some row =>
        obtain rfl : queued = .Outbound row.port entry.pending.source 0#u8 entry.hop_limit entry.df_mode := by
          obtain ⟨old, new, readOld, readNew, at0, isNew⟩ := entries
          have now : new[slot]? = some (udpEntryReserved entry sockets.udp.Pending.NONE) := by
            show new.val[slot.val]? = _
            rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1
          unfold sockets.udp_calls.UdpSockets.outbound at out
          dsimp only [udpEntryReserved] at out readNew now
          rw [readRow, Std.bind_ok, readNew, Std.bind_ok] at out
          simp only [core.slice.Slice.get, Std.bind_ok, now] at out
          exact (Library.ok_inj out).symm
        dsimp only at ran
        obtain ⟨now, placed, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨b, same_, ran⟩ := Library.bind_ok_inv ran
        have isSame : b = decide (now = some entry.pending.place) := by
          cases now with
          | none => exact (Library.ok_inj same_).symm
          | some p =>
            dsimp only at same_
            by_cases h : p = entry.pending.place
            · subst h; simp at same_; simp [← same_]
            · simp [h] at same_; simp [← same_, h]
        by_cases stays : now = some entry.pending.place
        · subst stays
          obtain rfl : b = true := by simpa using isSame
          simp only [↓reduceIte] at ran
          obtain ⟨⟨o3, tx⟩, reserved, ran⟩ := Library.bind_ok_inv ran
          simp only [uncurry_apply_pair] at ran
          have taken : o3 = some entry.pending.place := by
            unfold Queue.reserve at reserved
            rw [placed, Std.bind_ok] at reserved
            obtain ⟨_, _, reserved⟩ := Library.bind_ok_inv reserved
            obtain ⟨_, _, reserved⟩ := Library.bind_ok_inv reserved
            obtain ⟨_, _, reserved⟩ := Library.bind_ok_inv reserved
            obtain ⟨⟨_, _⟩, _, reserved⟩ := Library.bind_ok_inv reserved
            obtain ⟨_, _, reserved⟩ := Library.bind_ok_inv reserved
            obtain ⟨_, _, reserved⟩ := Library.bind_ok_inv reserved
            obtain ⟨_, _, reserved⟩ := Library.bind_ok_inv reserved
            exact (Prod.mk.inj (Library.ok_inj reserved)).1.symm
          subst taken
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact .queued selected spent placed reserved (udpQueue_reserve_appended storage.metas reserved)
            (udpSplitRowWritten_of_back storage.rows mutRow _) entries rfl
        · obtain rfl : b = false := by simpa [stays] using isSame
          simp only [Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact .moved selected spent readRow placed stays (udpSplitRowsSame_of_back storage.rows mutRow) entries rfl

/-- With no reservation in the entry, `send_written` returns, with `InvalidCount`. -/
theorem udpSockets_send_written_of_none {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : EntriesLaw udp) {table : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize}
    {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp table handle slot entry)
    (none_ : entry.pending.len = core.num.Usize.MAX) :
    ∃ final, sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Err .InvalidCount, final) := by
  obtain ⟨es, back, readEs, mutEs, _⟩ := entriesLaw table.entries
  obtain ⟨es', readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  unfold sockets.udp_calls.UdpSockets.send_written
  simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, none_,
    ↓reduceIte]
  exact ⟨_, rfl⟩

/-- `send_written` takes a reservation the queue takes, and writes the one row back. -/
theorem udpSockets_send_written_writes {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {table : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {tx : Queue U P}
    (selected : UdpSplitEntryAt udp table handle slot entry) (reserved : entry.pending.len ≠ core.num.Usize.MAX)
    {rowBack : Option (Socket U P) → Rows}
    (mutRow : (rowsOf udp).row_mut table.udp.rows slot = ok (some row, rowBack))
    (placed : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place))
    (ran : Queue.reserve (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.tx entry.pending.local entry.pending.remote
      entry.pending.port (.Outbound row.port entry.pending.source 0#u8 entry.hop_limit entry.df_mode)
      entry.pending.len = ok (some entry.pending.place, tx)) :
    ∃ entries, sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Ok (), { table with
      udp := { table.udp with rows := rowBack (some { row with tx := tx }) }, entries := entries }) := by
  obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw table.entries
  obtain ⟨es', readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  obtain ⟨o, rowBack', readRow, mutRow'⟩ := storage.rows.1 table.udp.rows slot
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutRow.symm.trans mutRow'))
  have out : sockets.udp_calls.UdpSockets.outbound udp
      { table with entries := back (es.set_opt slot (some { entry with pending := sockets.udp.Pending.NONE })) }
      slot entry.pending.source =
        ok (.Outbound row.port entry.pending.source 0#u8 entry.hop_limit entry.df_mode) := by
    obtain ⟨old, new, readOld, readNew, at0, isNew⟩ :=
      udpSplitEntryWritten_of_back readEs keepEs at_ { entry with pending := sockets.udp.Pending.NONE }
    have now : new[slot]? = some { entry with pending := sockets.udp.Pending.NONE } := by
      show new.val[slot.val]? = _
      rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1
    unfold sockets.udp_calls.UdpSockets.outbound
    dsimp only
    rw [readRow, Std.bind_ok, readNew, Std.bind_ok]
    simp only [core.slice.Slice.get, Std.bind_ok, now]
  unfold sockets.udp_calls.UdpSockets.send_written
  simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, reserved,
    ↓reduceIte, out, mutRow, placed, ran]
  exact ⟨_, rfl⟩

/-- `send_written` takes a reservation the queue takes. -/
theorem udpSockets_send_written_of_reserve {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {table : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P} {tx : Queue U P}
    (selected : UdpSplitEntryAt udp table handle slot entry) (reserved : entry.pending.len ≠ core.num.Usize.MAX)
    (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
    (placed : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place))
    (ran : Queue.reserve (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.tx entry.pending.local entry.pending.remote
      entry.pending.port (.Outbound row.port entry.pending.source 0#u8 entry.hop_limit entry.df_mode)
      entry.pending.len = ok (some entry.pending.place, tx)) :
    ∃ after, sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Ok (), after) := by
  obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 table.udp.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans readRow)
  obtain ⟨_, done_⟩ := udpSockets_send_written_writes storage entriesLaw selected reserved mutRow placed ran
  exact ⟨_, done_⟩

/-- A reservation is spent once: after a `send_written` that found its socket, the next
one is `InvalidCount`, whatever the first answered. -/
theorem udpSockets_send_written_spent {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (answer, after)) :
    ∃ final, sockets.udp_calls.UdpSockets.send_written udp after handle = ok (.Err .InvalidCount, final) := by
  obtain ⟨es, _, readEs, _, _⟩ := entriesLaw before.entries
  obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
  have wrote : UdpSplitEntryWritten udp before.entries after.entries slot entry
      (udpEntryReserved entry sockets.udp.Pending.NONE) := by
    cases udpSockets_send_written_call storage entriesLaw ran with
    | invalidHandle refused => rw [named] at refused; cases Library.ok_inj refused
    | noRoom sel _ entries | noRow sel _ _ entries | moved sel _ _ _ _ _ entries | queued sel _ _ _ _ _ entries =>
      obtain ⟨rfl, rfl⟩ := selected.unique sel
      exact entries
  exact udpSockets_send_written_of_none entriesLaw (wrote.selects selected rfl)
    (by simp only [udpEntryReserved, sockets.udp.Pending.NONE])

/-- A handle whose row is past the table, or whose tag the entry there does not have,
as after a close or when the row was named again: both calls answer `InvalidHandle`
and leave the same table. -/
theorem udpSplit_invalidHandle {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {handle : sockets.UdpHandle} {entries : Slice sockets.UdpEntry}
    (read : (entriesOf udp).as_ref table.entries = ok entries)
    (other : ∀ entry, entries.val[handle.row.val]? = some entry → entry.tag ≠ handle.tag) :
    (∀ {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) len to_, ∃ back, sockets.udp_calls.UdpSockets.send_room udp table st handle len to_ =
      ok (.Err .InvalidHandle, back) ∧ ∀ returned, back returned = table) ∧
    sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Err .InvalidHandle, table) := by
  have refused : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()) := by
    rw [udpRow_of_eq read]
    cases h : entries.val[handle.row.val]? with
    | none => rfl
    | some entry => dsimp only; rw [ite_eq_right (other entry h)]
  refine ⟨fun st len to_ => ⟨fun _ => table, ?_, fun _ => rfl⟩, ?_⟩
  · unfold sockets.udp_calls.UdpSockets.send_room
    rw [refused, Std.bind_ok]
  · unfold sockets.udp_calls.UdpSockets.send_written
    rw [refused, Std.bind_ok]

end StackGlue.Poll
