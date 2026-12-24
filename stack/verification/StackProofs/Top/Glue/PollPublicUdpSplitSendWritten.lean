import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource

/-! # The native results of `send_written`

Each literal call is one that `UdpSendWrittenCall` describes, so it never answers
`WouldBlock`: the queue is asked for the place twice, and answers the same. The body of `send_written` is read here only. -/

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

/-- The entry a send of `slot` with the check `check` queues, once the reservation is gone. -/
private theorem outbound_spent {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : UdpSocks} {entries : UE}
    {slot : Usize} {entry : sockets.UdpEntry} {row : Socket U P}
    (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
    (wrote : UdpSplitEntryWritten udp before.entries entries slot entry
      (udpEntryReserved entry sockets.udp.Pending.NONE)) (check : SourceCheck) :
    sockets.udp_calls.UdpSockets.outbound udp { before with entries := entries } slot check =
      ok (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) := by
  obtain ⟨old, new, _, readNew, at_, isNew⟩ := wrote
  have now : new[slot]? = some (udpEntryReserved entry sockets.udp.Pending.NONE) := by
    show new.val[slot.val]? = _
    rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1
  unfold sockets.udp_calls.UdpSockets.outbound
  dsimp only
  rw [read, Std.bind_ok, readNew, Std.bind_ok]
  simp only [core.slice.Slice.get, Std.bind_ok, now, udpEntryReserved]

section Runs

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : sockets.udp.UdpSockets UM UE U P Rows Addr}
  {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}

/-- A handle that names no socket changes nothing. -/
theorem udpSockets_send_written_of_stale (refused : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ())) :
    sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidHandle, table) := by
  unfold sockets.udp_calls.UdpSockets.send_written
  rw [refused, Std.bind_ok]

/-- With no reservation in the entry, `send_written` returns, with `InvalidCount`. -/
theorem udpSockets_send_written_of_none (entriesLaw : EntriesLaw udp)
    (selected : UdpSplitEntryAt udp table handle slot entry) (none_ : entry.pending.len = core.num.Usize.MAX) :
    ∃ final, sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidCount, final) := by
  obtain ⟨es, back, readEs, mutEs, _⟩ := entriesLaw table.entries
  obtain ⟨es', readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  unfold sockets.udp_calls.UdpSockets.send_written
  simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, none_,
    ↓reduceIte]
  exact ⟨_, rfl⟩

/-- A reservation whose row the layer does not have is refused. -/
theorem udpSockets_send_written_of_noRow (entriesLaw : EntriesLaw udp)
    (selected : UdpSplitEntryAt udp table handle slot entry) (reserved : entry.pending.len ≠ core.num.Usize.MAX)
    (missing : (rowsOf udp).row table.udp.rows slot = ok none) :
    ∃ final, sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidHandle, final) := by
  obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw table.entries
  obtain ⟨es', readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  have readNew := keepEs (es.set_opt slot (some { entry with pending := sockets.udp.Pending.NONE }))
    (by simp [Slice.length, Slice.set_opt_val_eq])
  unfold sockets.udp_calls.UdpSockets.send_written
  simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, reserved,
    ↓reduceIte, readNew, core.slice.Slice.get, missing]
  split <;> exact ⟨_, rfl⟩

/-- A reservation the queue would put elsewhere now, or nowhere, is lost. -/
theorem udpSockets_send_written_of_moved (entriesLaw : EntriesLaw udp)
    (selected : UdpSplitEntryAt udp table handle slot entry) (reserved : entry.pending.len ≠ core.num.Usize.MAX)
    {row : Socket U P} (read : (rowsOf udp).row table.udp.rows slot = ok (some row)) {now : Option Usize}
    (placed : udpSplitPlace udp row entry.pending.len = ok now) (elsewhere : now ≠ some entry.pending.place) :
    ∃ final, sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidCount, final) := by
  obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw table.entries
  obtain ⟨es', readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  obtain ⟨old, new, _, readNew, at0, isNew⟩ :=
    udpSplitEntryWritten_of_back readEs keepEs at_ { entry with pending := sockets.udp.Pending.NONE }
  have next : new[slot]? = some { entry with pending := sockets.udp.Pending.NONE } := by
    show new.val[slot.val]? = _
    rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1
  unfold sockets.udp_calls.UdpSockets.send_written
  simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, reserved,
    ↓reduceIte, readNew, core.slice.Slice.get, next, read, placed]
  cases now with
  | none =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  | some at_ =>
    have moved : at_ ≠ entry.pending.place := fun same => elsewhere (congrArg some same)
    simp only [moved, ↓reduceIte, Std.bind_ok, Bool.false_eq_true]
    exact ⟨_, rfl⟩

/-- A datagram native code refuses now is not queued, and its reservation is lost. -/
theorem udpSockets_send_written_of_refused (entriesLaw : EntriesLaw udp)
    (selected : UdpSplitEntryAt udp table handle slot entry) (reserved : entry.pending.len ≠ core.num.Usize.MAX)
    {row : Socket U P} (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
    (placed : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place))
    {why : sockets.udp.UdpSendError}
    (now : UdpEndsNow udp table st slot entry.df_mode entry.pending.to entry.pending.len (.Err why)) :
    ∃ entries, sockets.udp_calls.UdpSockets.send_written udp table st handle =
      ok (.Err why, { table with entries := entries }) := by
  obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw table.entries
  obtain ⟨es', readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  obtain ⟨old, new, _, readNew, at0, isNew⟩ :=
    udpSplitEntryWritten_of_back readEs keepEs at_ { entry with pending := sockets.udp.Pending.NONE }
  have next : new[slot]? = some { entry with pending := sockets.udp.Pending.NONE } := by
    show new.val[slot.val]? = _
    rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1
  unfold sockets.udp_calls.UdpSockets.send_written
  simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, reserved,
    ↓reduceIte, readNew, core.slice.Slice.get, next, read, placed, ends_now_entries, ends_now_iff.2 now,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    Std.bind_tc_ok]
  exact ⟨_, rfl⟩

/-- `send_written` takes a reservation the queue takes and native code judges good now, and
writes the one row back. -/
theorem udpSockets_send_written_writes (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {row : Socket U P} {tx : Queue U P} {loc rem : addresses.Address} {check : SourceCheck}
    (selected : UdpSplitEntryAt udp table handle slot entry) (reserved : entry.pending.len ≠ core.num.Usize.MAX)
    {rowBack : Option (Socket U P) → Rows}
    (mutRow : (rowsOf udp).row_mut table.udp.rows slot = ok (some row, rowBack))
    (placed : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place))
    (now : UdpEndsNow udp table st slot entry.df_mode entry.pending.to entry.pending.len (.Ok (loc, rem, check)))
    (ran : Queue.reserve (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.tx loc rem entry.pending.to.remote.port
      (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode)
      entry.pending.len = ok (some entry.pending.place, tx)) :
    ∃ entries, sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Ok (), { table with
      udp := { table.udp with rows := rowBack (some { row with tx := tx }) }, entries := entries }) := by
  obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw table.entries
  obtain ⟨es', readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  obtain ⟨o, rowBack', readRow, mutRow'⟩ := storage.rows.1 table.udp.rows slot
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutRow.symm.trans mutRow'))
  have wrote := udpSplitEntryWritten_of_back readEs keepEs at_ (udpEntryReserved entry sockets.udp.Pending.NONE)
  have out := outbound_spent readRow wrote check
  obtain ⟨old, new, _, readNew, at0, isNew⟩ := wrote
  have next : new[slot]? = some (udpEntryReserved entry sockets.udp.Pending.NONE) := by
    show new.val[slot.val]? = _
    rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1
  unfold udpEntryReserved at out readNew next
  unfold sockets.udp_calls.UdpSockets.send_written
  simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, reserved,
    ↓reduceIte, readNew, core.slice.Slice.get, next, readRow, placed, ends_now_entries, ends_now_iff.2 now,
    core.result.Result.Insts.CoreOpsTry.branch, out, mutRow, ran]
  exact ⟨_, rfl⟩

/-- `send_written` takes a reservation the queue takes and native code judges good now. -/
theorem udpSockets_send_written_of_reserve (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {row : Socket U P} {tx : Queue U P} {loc rem : addresses.Address} {check : SourceCheck}
    (selected : UdpSplitEntryAt udp table handle slot entry) (reserved : entry.pending.len ≠ core.num.Usize.MAX)
    (read : (rowsOf udp).row table.udp.rows slot = ok (some row))
    (placed : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place))
    (now : UdpEndsNow udp table st slot entry.df_mode entry.pending.to entry.pending.len (.Ok (loc, rem, check)))
    (ran : Queue.reserve (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row.tx loc rem entry.pending.to.remote.port
      (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode)
      entry.pending.len = ok (some entry.pending.place, tx)) :
    ∃ after, sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Ok (), after) := by
  obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 table.udp.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans readRow)
  obtain ⟨_, done_⟩ := udpSockets_send_written_writes storage entriesLaw selected reserved mutRow placed now ran
  exact ⟨_, done_⟩

end Runs

/-- What every `send_written` writes, whatever the reservation holds: a call that finds its socket
takes the entry's reservation away, and writes at most the socket's row. A refusal leaves the layer
as it was. -/
inductive UdpSendWrittenFrame (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.udp.UdpSendError) : UdpSocks → Prop
  /-- No entry has the handle's tag on the handle's row. -/
  | stale (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Err ()))
      (refused : answer = .Err .InvalidHandle) : UdpSendWrittenFrame udp before handle answer before
  | wrote {after : UdpSocks} {slot : Usize} {entry : sockets.UdpEntry}
      (selected : UdpSplitEntryAt udp before handle slot entry)
      (entries : UdpSplitEntryWritten udp before.entries after.entries slot entry
        (udpEntryReserved entry sockets.udp.Pending.NONE))
      (count : (rowsOf udp).count after.udp.rows = (rowsOf udp).count before.udp.rows)
      (other : ∀ j, j ≠ slot → (rowsOf udp).row after.udp.rows j = (rowsOf udp).row before.udp.rows j)
      (frame : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries })
      (refused : answer ≠ .Ok () → after.udp = before.udp) : UdpSendWrittenFrame udp before handle answer after

private theorem send_written_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (answer, after)) :
    (SliceLawful (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst → UdpSendWrittenCall udp before st handle answer after) ∧
      UdpSendWrittenFrame udp before handle answer after := by
  unfold sockets.udp_calls.UdpSockets.send_written at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨fun _ => .invalidHandle named, .stale named rfl⟩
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
      exact ⟨fun _ => .noRoom selected spent entries rfl, .wrote selected entries rfl (fun _ _ => rfl) rfl fun _ => rfl⟩
    · have readNew := keepEs (es.set_opt slot (some { entry with pending := sockets.udp.Pending.NONE }))
        (by simp [Slice.length, Slice.set_opt_val_eq])
      have next : (es.set_opt slot (some { entry with pending := sockets.udp.Pending.NONE }))[slot]? =
          some { entry with pending := sockets.udp.Pending.NONE } := by
        show (es.set_opt slot _).val[slot.val]? = _
        rw [Slice.set_opt_val_eq, udpList_set_opt]
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1
      obtain ⟨o, rowBack, readRow, mutRow⟩ := rows.1 before.udp.rows slot
      simp only [spent, ↓reduceIte, readNew, Std.bind_ok, core.slice.Slice.get, next, readRow] at ran
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨fun _ => .noRow selected spent readRow entries rfl,
          .wrote selected entries rfl (fun _ _ => rfl) rfl fun _ => rfl⟩
      | some row =>
        have same_ : UdpSplitRowsSame udp before.udp.rows before.udp.rows := ⟨rfl, fun _ => rfl⟩
        dsimp only at ran
        obtain ⟨now, placed, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨b, isB, ran⟩ := Library.bind_ok_inv ran
        have isSame : b = decide (now = some entry.pending.place) := by
          cases now with
          | none => exact (Library.ok_inj isB).symm
          | some p =>
            dsimp only at isB
            by_cases h : p = entry.pending.place
            · subst h; simp at isB; simp [← isB]
            · simp [h] at isB; simp [← isB, h]
        by_cases stays : now = some entry.pending.place
        · subst stays
          obtain rfl : b = true := by simpa using isSame
          simp only [↓reduceIte, ends_now_entries] at ran
          obtain ⟨judged, judge, ran⟩ := Library.bind_ok_inv ran
          have judge := ends_now_iff.1 judge
          cases judged with
          | Err why =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, Std.bind_tc_ok] at ran
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
            exact ⟨fun _ => .refused selected spent readRow placed judge same_ entries rfl,
              .wrote selected entries rfl (fun _ _ => rfl) rfl fun _ => rfl⟩
          | Ok ends =>
            obtain ⟨loc, rem, check⟩ := ends
            cases judge with
            | @taken row' _ read' found held =>
              obtain rfl := Option.some.inj (Library.ok_inj (readRow.symm.trans read'))
              obtain rfl := (udpSplitEnds_source (udpSendEnds_taken found)).2.2.1
              have out := outbound_spent readRow entries check
              simp only [udpEntryReserved] at out
              simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, out, mutRow,
                uncurry_apply_pair] at ran
              obtain ⟨⟨taken, tx⟩, reserved, ran⟩ := Library.bind_ok_inv ran
              obtain rfl := udpQueue_reserve_place placed reserved
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
              have wrote := udpSplitRowWritten_of_back rows mutRow { row with tx := tx }
              exact ⟨fun metas => .queued selected spent placed reserved (udpQueue_reserve_appended metas reserved)
                wrote entries rfl found held, .wrote selected entries wrote.count wrote.other rfl fun no => (no rfl).elim⟩
        · obtain rfl : b = false := by simpa [stays] using isSame
          simp only [Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact ⟨fun _ => .moved selected spent readRow placed stays same_ entries rfl,
            .wrote selected entries rfl (fun _ _ => rfl) rfl fun _ => rfl⟩

theorem udpSockets_send_written_call {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (answer, after)) :
    UdpSendWrittenCall udp before st handle answer after :=
  (send_written_run storage.rows entriesLaw ran).1 storage.metas

theorem udpSockets_send_written_frame {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (answer, after)) :
    UdpSendWrittenFrame udp before handle answer after :=
  (send_written_run rows entriesLaw ran).2

/-- A reservation is spent once: after a `send_written` that found its socket, the next
one is `InvalidCount`, whatever the first answered. -/
theorem udpSockets_send_written_spent {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (answer, after))
    {R' M' : Std.Usize} (later : fictionet_stack.Stack R' M') :
    ∃ final, sockets.udp_calls.UdpSockets.send_written udp after later handle = ok (.Err .InvalidCount, final) := by
  obtain ⟨es, _, readEs, _, _⟩ := entriesLaw before.entries
  obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
  have wrote : UdpSplitEntryWritten udp before.entries after.entries slot entry
      (udpEntryReserved entry sockets.udp.Pending.NONE) := by
    cases udpSockets_send_written_frame storage.rows entriesLaw ran with
    | stale refused => rw [named] at refused; cases Library.ok_inj refused
    | wrote sel entries =>
      obtain ⟨rfl, rfl⟩ := selected.unique sel
      exact entries
  exact udpSockets_send_written_of_none entriesLaw (wrote.selects selected rfl)
    (by simp only [udpEntryReserved, sockets.udp.Pending.NONE])

end StackGlue.Poll
