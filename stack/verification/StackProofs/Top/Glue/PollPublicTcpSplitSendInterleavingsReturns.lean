import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsState
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec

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

/-- The connection's sequence numbers leave place for a whole buffer. -/
def TcpSendSequenceRoom (laws : TcpStorageLaws TcpMem) (conn : conn.Conn B G) : Prop :=
  conn.incarnation.send.una.val + ((bufLaw laws).view conn.send_buffer.storage).length + 4 + seq.CYCLE.val <
    seq.LIMIT.val

/-- The layer takes `count` octets on this row. SYN-SENT and SYN-RECEIVED queue data
too; `send_room` gives no room there. -/
structure TcpConnTakes (laws : TcpStorageLaws TcpMem) (conn : conn.Conn B G) (count : Usize) : Prop where
  state : conn.incarnation.state = .SynSent ∨ conn.incarnation.state = .SynReceived ∨
    conn.incarnation.state = .Established ∨ conn.incarnation.state = .CloseWait
  fin : conn.incarnation.send.fin = .None
  sequence : TcpSendSequenceRoom laws conn
  room : count.val ≤ ((bufLaw laws).view conn.send_buffer.storage).length - conn.send_buffer.len.val

/-- `send_name` returns. It names the row when it is the live connection the entry opened,
and refuses in every other case. -/
theorem tcpSockets_send_name_returns (laws : TcpStorageLaws TcpMem) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (wf : ∀ conn, (TcpRows).row table.host.rows slot = ok (some conn) → RingWf (bufLaw laws) conn.send_buffer)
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
      refine .inr ⟨fun ⟨_, seen, _⟩ => (by cases unique seen), said (status := none) ?_⟩
      unfold stream.Tcp.status
      rw [readRow, Std.bind_ok]
    | some conn =>
      have dead : ¬ TcpEntryLive entry conn → ¬ ∃ conn, (TcpRows).row table.host.rows slot = ok (some conn) ∧
          TcpEntryLive entry conn := by
        rintro no ⟨_, seen, live⟩
        obtain rfl := Option.some.inj (unique seen)
        exact no live
      have status : stream.Tcp.status TcpMem table.host ⟨slot, generation⟩ =
          if conn.orphaned = false ∧ conn.generation = generation then
            tcp_status_of (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
              (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst conn else ok none := by
        unfold stream.Tcp.status
        rw [readRow, Std.bind_ok]
        dsimp only
        unfold fictionet_layer_tcp.conn.Conn.matches_name
        cases conn.orphaned with
        | true => simp [Std.bind_ok]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, decide_eq_true_eq, true_and]
      by_cases own : conn.orphaned = false ∧ conn.generation = generation
      · rw [ite_eq_left own] at status
        obtain ⟨_, ran, closed, live⟩ := TcpLayerTopHandshakeSpecs.tcp_status_of_spec laws conn (wf _ readRow)
        have answer := said (status.trans ran)
        by_cases state : conn.incarnation.state = .Closed
        · rw [closed state] at answer
          exact .inr ⟨dead fun live => live.state state, answer⟩
        · obtain ⟨_, _, _, rfl, _⟩ := live state
          refine .inl ⟨conn, readRow, ⟨by rw [own.2]; exact opened, own.1, state⟩, ?_⟩
          rw [own.2]
          exact answer
      · rw [ite_eq_right own] at status
        refine .inr ⟨dead fun live => own ⟨live.owned, ?_⟩, said status⟩
        exact Option.some.inj (live.opened.symm.trans opened)

/-- The layer's SEND on a live row returns, and takes the octets exactly when the row
does. -/
theorem tcpHostCall_send_returns (laws : TcpStorageLaws TcpMem) {host : Tcp TM B G C O} {now : U64} {slot : Usize}
    {conn : conn.Conn B G} (wf : RingWf (bufLaw laws) conn.send_buffer)
    (read : (TcpRows).row host.rows slot = ok (some conn)) (owned : conn.orphaned = false) (count : Usize) :
    ∃ said next, Tcp.host_call TcpMem host now (.SendWritten ⟨slot, conn.generation⟩ count false) =
      ok (said, next) ∧
      ((said = .Taken ∧ TcpConnTakes laws conn count) ∨
        ((∃ e, said = .Refused e) ∧ ¬ TcpConnTakes laws conn count)) := by
  obtain ⟨moment, stepped, clock⟩ : ∃ moment stepped, Tcp.step_clock TcpMem host now = ok (moment, stepped) := by
    rw [TcpLayerStepClock.step_clock_eq]
    exact ⟨_, _, rfl⟩
  have rows : stepped.rows = host.rows := by
    rw [TcpLayerStepClock.step_clock_ite] at clock
    split at clock <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj clock; rfl)
  obtain ⟨_, back, read', edit⟩ := laws.rows.1 host.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have matched : fictionet_layer_tcp.conn.Conn.matches_name (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
      (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
      (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst conn conn.generation = ok true := by
    unfold fictionet_layer_tcp.conn.Conn.matches_name
    simp only [owned, Bool.false_eq_true, ↓reduceIte, decide_true]
  have later : ∃ at_, (if moment > conn.now then ok moment else ok conn.now : Result U64) = ok at_ := by
    split <;> exact ⟨_, rfl⟩
  obtain ⟨at_, later⟩ := later
  obtain ⟨said, conn', sent, _, _, _, _, refused, taken⟩ :=
    TcpLayerTopDataUser.user_send_written_spec (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
      (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { conn with now := at_ } count false wf
  obtain ⟨refusal, refusalRun, open_, _⟩ := TcpLayerTopDataUser.user_send_refusal_spec { conn with now := at_ }
  have whole : ∀ {answer}, (match said with
        | .Ok _ => ok (fictionet_interface_streams.tcp.TcpHostAnswer.Taken, { stepped with rows := back (some conn') })
        | .Err e => do
          let te ← tcp_error_of e
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te, { stepped with rows := back (some conn') }) :
        Result (fictionet_interface_streams.tcp.TcpHostAnswer × Tcp TM B G C O)) = answer →
      Tcp.host_call TcpMem host now (.SendWritten ⟨slot, conn.generation⟩ count false) = answer := by
    rintro _ rfl
    rw [TcpEffect.Tcp.host_call_eq, clock, Std.bind_ok]
    simp only [uncurry_apply_pair, TcpEffect.Tcp.host_send_eq]
    rw [rows, edit, Std.bind_ok]
    simp only [uncurry_apply_pair]
    rw [matched, Std.bind_ok]
    simp only [↓reduceIte]
    rw [later, Std.bind_ok, sent, Std.bind_ok]
    rfl
  cases said with
  | Ok _ =>
    obtain ⟨none, room, sequence, _⟩ := taken rfl
    refine ⟨_, _, whole rfl, .inl ⟨rfl, ?_⟩⟩
    obtain ⟨fin, state⟩ := open_.mp (Library.ok_inj (refusalRun.symm.trans none))
    exact ⟨state, fin, sequence, room⟩
  | Err e =>
    obtain ⟨te, error⟩ : ∃ te, tcp_error_of e = ok te := by cases e <;> exact ⟨_, rfl⟩
    refine ⟨_, _, whole (by dsimp only; rw [error, Std.bind_ok]), .inr ⟨⟨_, rfl⟩, fun takes => ?_⟩⟩
    have none := open_.mpr ⟨takes.fin, takes.state⟩
    rw [none] at refusalRun
    rcases (refused e rfl).2 with some_ | ⟨_, _, past | over⟩
    · cases Library.ok_inj (refusalRun.symm.trans some_)
    · exact Nat.not_lt.mpr past takes.sequence
    · exact Nat.not_lt.mpr takes.room over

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
  · obtain ⟨said, next, called, _⟩ :=
      tcpHostCall_send_returns laws (wf _ _ readRow) readRow live.owned (now := dropped.now) count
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
      obtain ⟨_, _, called', outcome⟩ :=
        tcpHostCall_send_returns laws (wf _ _ read) read live.owned (now := table.now) count
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj (called.symm.trans called')
      rcases outcome with ⟨rfl, takes⟩ | ⟨⟨_, rfl⟩, no⟩
      · exact ⟨fun _ => ⟨current, fits, conn, read, live, takes⟩, fun _ => ⟨_, ran⟩⟩
      · refine ⟨fun taken => (not_ok (by simp [tcpWrittenAnswer]) taken).elim, fun ⟨_, _, conn', read', _, takes⟩ => ?_⟩
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
        exact (no takes).elim
    · cases Library.ok_inj (named.ran.symm.trans unnamed)

end StackGlue.Poll
