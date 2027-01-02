import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsState
import TcpLayer.Top.Calls.SendWritten
import TcpLayer.Top.Calls.Status

/-! # `send_written` returns, and what it answers

On every table with lawful storage whose send rings are well formed the call returns, and
the answer is read from the entry and the row as they are when it is made. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The row is the live connection the entry opened. -/
structure TcpEntryLive (entry : sockets.TcpEntry) (conn : conn.Conn B G) : Prop where
  opened : entry.opened = some conn.generation
  owned : conn.orphaned = false
  state : conn.incarnation.state ≠ .Closed

/-- The layer takes `count` octets on this row. -/
structure TcpConnTakes (laws : TcpStorageLaws TcpMem) (conn : conn.Conn B G) (count : Usize) : Prop
    extends TcpTop.TakesSend (bufLaw laws) conn where
  room : count.val ≤ ((bufLaw laws).view conn.send_buffer.storage).length - conn.send_buffer.len.val

/-- `send_name` returns. It names the row when it is the live connection the entry opened,
and refuses in every other case. -/
theorem tcpSockets_send_name_returns (laws : TcpStorageLaws TcpMem) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (wf : ∀ conn, (TcpRows).row table.host.rows slot = ok (some conn) → conn.orphaned = false →
      RingWf (bufLaw laws) conn.send_buffer)
    (selected : TcpEntryAt tcp table handle slot entry) :
    (∃ conn, (TcpRows).row table.host.rows slot = ok (some conn) ∧ TcpEntryLive entry conn ∧
      sockets.tcp_calls.TcpSockets.send_name tcp table slot = ok (.Ok ⟨slot, conn.generation⟩)) ∨
    ((¬ ∃ conn, (TcpRows).row table.host.rows slot = ok (some conn) ∧ TcpEntryLive entry conn) ∧
      sockets.tcp_calls.TcpSockets.send_name tcp table slot = ok (.Err .InvalidState)) := by
  obtain ⟨entries, read, at_⟩ := selected.read
  have named : sockets.tcp.TcpSockets.name_at tcp table slot =
      ok (entry.opened.map fun generation => ⟨slot, generation⟩) := by
    unfold sockets.tcp.TcpSockets.name_at
    simp only [read, Std.bind_ok, core.slice.Slice.get, at_]
    cases entry.opened <;> rfl
  cases opened : entry.opened with
  | none =>
    refine .inr ⟨fun ⟨_, _, live⟩ => (by rw [live.opened] at opened; cases opened), ?_⟩
    unfold sockets.tcp_calls.TcpSockets.send_name
    rw [named, opened, Option.map_none, Std.bind_ok]
  | some generation =>
    have said : ∀ {status}, stream.Tcp.status TcpMem table.host ⟨slot, generation⟩ = ok status →
        sockets.tcp_calls.TcpSockets.send_name tcp table slot =
          ok (if status.isSome then .Ok ⟨slot, generation⟩ else .Err .InvalidState) := by
      intro status ran
      unfold sockets.tcp_calls.TcpSockets.send_name
      rw [named, opened, Option.map_some, Std.bind_ok]
      dsimp only
      rw [ran, Std.bind_ok]
      cases status <;> rfl
    obtain ⟨held, _, readRow, _⟩ := laws.rows.1 table.host.rows slot
    have unique : ∀ {other}, (TcpRows).row table.host.rows slot = ok (some other) → held = some other := fun seen =>
      Library.ok_inj (readRow.symm.trans seen)
    cases held with
    | none =>
      refine .inr ⟨fun ⟨_, seen, _⟩ => (by cases unique seen), said (TcpTop.status_none
        (nm := ⟨slot, generation⟩) readRow fun _ same => by cases same)⟩
    | some conn =>
      have dead : ¬ TcpEntryLive entry conn → ¬ ∃ conn, (TcpRows).row table.host.rows slot = ok (some conn) ∧
          TcpEntryLive entry conn := by
        rintro no ⟨_, seen, live⟩
        obtain rfl := Option.some.inj (unique seen)
        exact no live
      by_cases live : TcpEntryLive entry conn
      · have same : conn.generation = generation := Option.some.inj (live.opened.symm.trans opened)
        obtain ⟨_, ran, _⟩ := TcpTop.status_held (nm := ⟨slot, generation⟩) readRow ⟨same, live.owned⟩
          live.state (wf _ readRow live.owned)
        refine .inl ⟨conn, readRow, live, ?_⟩
        rw [same]
        exact said ran
      · refine .inr ⟨dead live, said (TcpTop.status_none (nm := ⟨slot, generation⟩) readRow fun row same owned =>
          by_contra fun open_ => live ?_)⟩
        cases same
        exact ⟨by rw [owned.1]; exact opened, owned.2, open_⟩

/-- Every `send_written` returns. -/
theorem tcpSockets_send_written_returns (laws : TcpStorageLaws TcpMem) (entries : SliceLawful EntriesRef EntriesMut)
    {table : TcpSocks} (wf : TcpSendRingsWf laws table) (handle : sockets.TcpHandle) (count : Usize) :
    ∃ answer after, sockets.tcp_data.TcpSockets.send_written tcp table handle count = ok (answer, after) ∧
      TcpSendWrittenCall tcp table handle count answer after := by
  suffices returned : ∃ answer after,
      sockets.tcp_data.TcpSockets.send_written tcp table handle count = ok (answer, after) by
    obtain ⟨answer, after, ran⟩ := returned
    exact ⟨answer, after, ran, .of_run entries ran⟩
  obtain ⟨slice, _, read, _, _⟩ := entries table.entries
  have lookup : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ()) ∨
      ∃ slot entry, TcpEntryAt tcp table handle slot entry := by
    by_cases found : ∃ entry, slice[(UScalar.cast .Usize handle.row : Usize)]? = some entry ∧ entry.tag = handle.tag
    · obtain ⟨entry, at_, tag⟩ := found
      exact .inr ⟨_, entry, tcpSockets_row_of_ok_iff.mpr ⟨slice, entry, read, rfl, at_, tag⟩, u32_cast_usize_val _,
        ⟨slice, read, at_⟩, tag⟩
    · exact .inl (tcpSockets_row_of_err_of_ne read fun entry at_ tag => found ⟨entry, at_, tag⟩)
  rcases lookup with refused | ⟨slot, entry, selected⟩
  · exact ⟨_, _, tcpSockets_send_written_invalid_handle count refused⟩
  by_cases zero : count = 0#usize
  · subst zero
    obtain ⟨after, ran, _⟩ := tcpSockets_send_written_zero entries selected
    exact ⟨_, _, ran⟩
  by_cases past : entry.room_epoch ≠ table.epoch ∨ entry.room.val < count.val
  · obtain ⟨after, ran, _⟩ := tcpSockets_send_written_invalid_count entries selected zero past
    exact ⟨_, _, ran⟩
  obtain ⟨same, fits⟩ := not_or.mp past
  have current : entry.room_epoch = table.epoch := not_not.mp same
  obtain ⟨dropped, drop, cleared⟩ := tcpSockets_drop_room_at entries selected
  have epoch : dropped.epoch = table.epoch := by rw [cleared.frame]
  have host : dropped.host = table.host := by rw [cleared.frame]
  have cond : ¬ (entry.room_epoch != dropped.epoch || decide (count > entry.room)) = true := by
    have : ¬ count > entry.room := fits
    simp [epoch, current, this]
  unfold sockets.tcp_data.TcpSockets.send_written
  simp only [selected.selected, tcpSockets_room_at_at selected, drop, Std.bind_ok, uncurry_apply_pair]
  rw [ite_eq_right zero, ite_eq_right cond, cleared.send_name selected rfl rfl]
  rcases tcpSockets_send_name_returns laws (wf _) selected with ⟨conn, readRow, live, named⟩ | ⟨_, named⟩
  · obtain ⟨said, next, _, called, _⟩ := TcpTop.send_written_returns laws (nm := ⟨slot, conn.generation⟩)
      (wf _ _ readRow live.owned) readRow ⟨rfl, live.owned⟩ dropped.now count
    rw [← host] at called
    simp only [named, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, sockets.tcp.TcpSockets.mark_input,
      called, uncurry_apply_pair]
    cases said <;> exact ⟨_, _, rfl⟩
  · simp only [named, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    refine ⟨.Err .InvalidState, dropped, ?_⟩
    change Std.bind (Std.bind (ok _) _) _ = _
    rw [Std.bind_ok, Std.bind_ok]

/-- A positive count is taken exactly when the entry has that much room of this poll
count, the row is the live connection the entry opened, and the connection takes the
octets. Every other case is a refusal. Nothing here says who gave the room. -/
theorem tcpSockets_send_written_taken_iff (laws : TcpStorageLaws TcpMem)
    (entries : SliceLawful EntriesRef EntriesMut) {table : TcpSocks} (wf : TcpSendRingsWf laws table)
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {count : Usize}
    (selected : TcpEntryAt tcp table handle slot entry) (positive : count ≠ 0#usize) :
    (∃ after, sockets.tcp_data.TcpSockets.send_written tcp table handle count = ok (.Ok (), after)) ↔
      entry.room_epoch = table.epoch ∧ count.val ≤ entry.room.val ∧
        ∃ conn, (TcpRows).row table.host.rows slot = ok (some conn) ∧ TcpEntryLive entry conn ∧
          TcpConnTakes laws conn count := by
  obtain ⟨answer, after, ran, call⟩ := tcpSockets_send_written_returns laws entries wf handle count
  have same : ∀ {slot' entry'}, TcpEntryAt tcp table handle slot' entry' → slot' = slot ∧ entry' = entry := by
    intro slot' entry' other
    obtain rfl : slot' = slot := UScalar.eq_of_val_eq (other.row.trans selected.row.symm)
    obtain ⟨_, read, at_⟩ := selected.read
    obtain ⟨_, read', at_'⟩ := other.read
    obtain rfl := Library.ok_inj (read.symm.trans read')
    exact ⟨rfl, Option.some.inj (at_'.symm.trans at_)⟩
  have not_ok : answer ≠ .Ok () → ¬ ∃ after, sockets.tcp_data.TcpSockets.send_written tcp table handle count =
      ok (.Ok (), after) := fun other ⟨_, ran'⟩ => other (Library.ok_pair_inj (ran.symm.trans ran')).1
  cases call with
  | invalidHandle refused => cases Library.ok_inj (refused.symm.trans selected.selected)
  | zero _ none _ => exact (positive none).elim
  | invalidCount other _ past _ =>
    obtain ⟨rfl, rfl⟩ := same other
    refine ⟨fun taken => (not_ok (by simp) taken).elim, fun ⟨current, fits, _⟩ => ?_⟩
    rcases past with stale | over
    · exact (stale current).elim
    · exact (Nat.not_lt.mpr fits over).elim
  | noConnection other _ _ _ unnamed _ =>
    obtain ⟨rfl, rfl⟩ := same other
    refine ⟨fun taken => (not_ok (by simp) taken).elim, fun ⟨_, _, conn, read, live, _⟩ => ?_⟩
    rcases tcpSockets_send_name_returns laws (wf _) other with ⟨_, _, _, named⟩ | ⟨dead, _⟩
    · cases Library.ok_inj (named.symm.trans unnamed)
    · exact (dead ⟨conn, read, live⟩).elim
  | @called _ _ _ _ said other _ current fits named called _ _ =>
    obtain ⟨rfl, rfl⟩ := same other
    rcases tcpSockets_send_name_returns laws (wf _) other with ⟨conn, read, live, name_⟩ | ⟨_, unnamed⟩
    · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named.ran.symm.trans name_))
      obtain ⟨_, _, _, called', _, _, _, outcome⟩ := TcpTop.send_written_returns laws (nm := ⟨_, conn.generation⟩)
        (wf _ _ read live.owned) read ⟨rfl, live.owned⟩ table.now count
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj (called.symm.trans called')
      cases outcome with
      | taken takes room => exact ⟨fun _ => ⟨current, fits, conn, read, live, takes, room⟩, fun _ => ⟨_, ran⟩⟩
      | refused no =>
        refine ⟨fun taken => (not_ok (by simp [tcpWrittenAnswer]) taken).elim, fun ⟨_, _, conn', read', _, takes⟩ => ?_⟩
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
        exact (no ⟨takes.toTakesSend, takes.room⟩).elim
    · cases Library.ok_inj (named.ran.symm.trans unnamed)

end StackGlue.Poll
