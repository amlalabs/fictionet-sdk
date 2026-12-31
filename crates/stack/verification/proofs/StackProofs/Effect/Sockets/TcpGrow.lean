import FictionetStack.Groups.sockets_tcp_TcpSockets_grow
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Lemmas.TcpNotGrown
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import TcpLayer.Top.Calls.MemoryMut

/-! # `TcpSockets.grow`, the one place proofs read it

Growing puts one CLOSED row without memory and one empty entry after the others, or it leaves the table as it reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect.StorageSliceVec (TcpGrown TcpMemoryLaws)

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "Table" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `after` is the table `before` with one more row when `more`, which a handle can name. Only a table whose rows take
their memory at an open gets one. -/
structure TcpTableGrown (tcp : sockets.TcpMemory TM TE B G C O) (before after : Table) (more : Bool) : Prop where
  fields : after = { before with host := { before.host with rows := after.host.rows }, entries := after.entries }
  storage : TcpGrown tcp before.host.rows before.entries more after.host.rows after.entries
  gives : more = true → tcp.AT_OPEN = ok true
  width : more = true → ∀ rows,
    tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.host.rows =
      ok rows → ∃ row, sockets.row_u32 rows = ok (some row)

theorem TcpTableGrown.same (lawful : RowsLawful TcpRows) (table : Table) : TcpTableGrown tcp table table false :=
  ⟨rfl, StackGlue.Poll.TcpGrown.refused lawful _ _, nofun, nofun⟩

/-- `grow` answers whether there is one more row. -/
theorem tcpSockets_grow_exact (lawful : RowsLawful TcpRows) (memory : TcpMemoryLaws tcp) (gives : tcp.AT_OPEN = ok true)
    {before : Table} {rows : Usize}
    (counted : layer.Rows.count TcpRows before.host.rows = ok rows) :
    ∃ more after, sockets.tcp.TcpSockets.grow tcp before = ok (more, after) ∧ TcpTableGrown tcp before after more := by
  obtain ⟨width, named⟩ : ∃ width, sockets.row_u32 rows = ok width := by
    unfold sockets.row_u32
    simp only [lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  unfold sockets.tcp.TcpSockets.grow
  simp only [tcpSockets_rows_eq, counted, named, Std.bind_ok]
  cases width with
  | none => exact ⟨false, before, rfl, .same lawful before⟩
  | some row =>
    obtain ⟨more, rows, entries, ran, grown⟩ := memory.grow before.host.rows before.entries
    simp only [core.option.Option.is_some, TcpTop.memory_mut_eq, ran, Std.bind_ok,
      uncurry_apply_pair]
    exact ⟨more, { before with host := { before.host with rows }, entries }, rfl, rfl, grown, fun _ => gives, fun _ _ again =>
      ⟨row, Library.ok_inj (counted.symm.trans again) ▸ named⟩⟩

theorem tcpSockets_grown (lawful : RowsLawful TcpRows) (memory : TcpMemoryLaws tcp) (gives : tcp.AT_OPEN = ok true)
    {before after : Table} {more : Bool}
    (ran : sockets.tcp.TcpSockets.grow tcp before = ok (more, after)) : TcpTableGrown tcp before after more := by
  obtain ⟨_, counted, -⟩ := Library.bind_ok_inv (id ran)
  obtain ⟨_, _, again, grown⟩ := tcpSockets_grow_exact lawful memory gives ((tcpSockets_rows_eq before).symm.trans counted)
  cases Library.ok_inj (ran.symm.trans again)
  exact grown

/-- `grow` asked the storage, or no handle can name one row more. -/
theorem tcpSockets_grow_ran {before after : Table} {more : Bool}
    (ran : sockets.tcp.TcpSockets.grow tcp before = ok (more, after)) :
    tcp.grow before.host.rows before.entries = ok (more, after.host.rows, after.entries) ∨
      more = false ∧ after = before ∧ ∃ rows, sockets.tcp.TcpSockets.rows tcp before = ok rows ∧ sockets.row_u32 rows = ok none := by
  unfold sockets.tcp.TcpSockets.grow at ran
  obtain ⟨rows, counted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨width, named, ran⟩ := Library.bind_ok_inv ran
  cases width with
  | none => have ⟨no, same⟩ := Library.ok_pair_inj ran; exact .inr ⟨no.symm, same.symm, rows, counted, named⟩
  | some _ =>
    simp only [core.option.Option.is_some, TcpTop.memory_mut_eq, Std.bind_ok, uncurry_apply_pair] at ran
    obtain ⟨⟨_, _, _⟩, asked, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl asked

/-- An entry after it grew was there before, or it is empty. -/
theorem TcpTableGrown.entry {before after : Table} {more : Bool} (grown : TcpTableGrown tcp before after more)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {final : Slice sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok final) {i : Nat}
    {e : sockets.TcpEntry} (here : final.val[i]? = some e) :
    (∃ was, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok was ∧ was.val[i]? = some e) ∨
      e = .EMPTY := by
  obtain ⟨was, _, readWas, -⟩ := entriesLaw before.entries
  obtain ⟨_, again, is⟩ := grown.storage.entries _ readWas
  cases Library.ok_inj (read.symm.trans again)
  rw [is, List.getElem?_append] at here
  split at here
  · exact .inl ⟨was, readWas, here⟩
  · exact .inr (List.eq_of_mem_replicate (List.mem_of_getElem? here))

/-- The rows after it grew. -/
theorem TcpTableGrown.count {before after : Table} {more : Bool} (grown : TcpTableGrown tcp before after more)
    {rows : Usize} (counted : layer.Rows.count TcpRows before.host.rows = ok rows) :
    ∃ larger, layer.Rows.count TcpRows after.host.rows = ok larger ∧ larger.val = rows.val + more.toNat := by
  obtain ⟨_, length, is, -⟩ := grown.storage.rows
  obtain ⟨larger, now, many, -⟩ := is rows counted
  exact ⟨larger, now, length ▸ many⟩

variable (tcp) in
/-- The table has an entry for each of TCP's rows, and no more. A handle can name each. -/
def TcpTableSized (table : Table) : Prop :=
  ∃ rows entries, layer.Rows.count TcpRows table.host.rows = ok rows ∧
    tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries ∧ entries.length = rows.val ∧
      rows.val ≤ 2 ^ 32

theorem TcpTableGrown.sized {before after : Table} {more : Bool} (grown : TcpTableGrown tcp before after more)
    (sized : TcpTableSized tcp before) : TcpTableSized tcp after := by
  obtain ⟨rows, entries, counted, read, length, most⟩ := sized
  obtain ⟨larger, now, many⟩ := grown.count counted
  obtain ⟨new, readNew, is⟩ := grown.storage.entries _ read
  refine ⟨larger, new, now, readNew, by rw [Slice.length, is, many, ← length]; simp [Slice.length], ?_⟩
  cases more with
  | false => exact many.trans_le most
  | true =>
    obtain ⟨row, named⟩ := grown.width rfl rows counted
    have below : row.val < 2 ^ 32 := row.hBounds
    rw [StackGlue.Poll.row_u32_cast_back named, U32.cast_Usize_val_eq] at many
    exact many.trans_le below

end StackEffect
