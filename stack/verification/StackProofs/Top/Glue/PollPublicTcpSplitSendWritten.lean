import StackProofs.Top.Glue.PollPublicTcpSplitSendRoom
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain

/-! # The native results of `send_written`

Each literal call is one that `TcpSendWrittenCall` describes. Zero, an invalid
count and a refused handle are stated as runs, on every table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- `drop_room` on a selected entry clears the room length and nothing else. -/
theorem tcpSockets_drop_room_at (law : SliceLawful EntriesRef EntriesMut) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (selected : TcpEntryAt tcp table handle slot entry) :
    ∃ after, sockets.tcp_calls.TcpSockets.drop_room tcp table slot = ok after ∧
      TcpEntryWritten tcp table after slot entry { entry with room := 0#usize } := by
  obtain ⟨entries, back, write, read, wrote⟩ := tcpEntry_write law selected { entry with room := 0#usize }
  refine ⟨_, ?_, wrote⟩
  unfold sockets.tcp_calls.TcpSockets.drop_room
  simp only [write, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut, read]

/-- The length and the poll count of a selected entry's room. -/
theorem tcpSockets_room_at_at {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} (selected : TcpEntryAt tcp table handle slot entry) :
    sockets.tcp_data.TcpSockets.room_at tcp table slot = ok (entry.room, entry.room_epoch) := by
  obtain ⟨entries, read, at_⟩ := selected.read
  unfold sockets.tcp_data.TcpSockets.room_at
  simp only [read, Std.bind_ok, core.slice.Slice.get, at_]

/-- Clearing a room does not change which connection the entry names. -/
theorem TcpEntryWritten.send_name {before after : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry next : sockets.TcpEntry} (written : TcpEntryWritten tcp before after slot entry next)
    (selected : TcpEntryAt tcp before handle slot entry) (tag : next.tag = entry.tag)
    (opened : next.opened = entry.opened) :
    sockets.tcp_calls.TcpSockets.send_name tcp after slot =
      sockets.tcp_calls.TcpSockets.send_name tcp before slot := by
  obtain ⟨old, readOld, atOld⟩ := selected.read
  obtain ⟨new, readNew, atNew⟩ := (written.selects selected tag).read
  have host : after.host = before.host := by rw [written.frame]
  unfold sockets.tcp_calls.TcpSockets.send_name sockets.tcp.TcpSockets.name_at
  simp only [readOld, readNew, Std.bind_ok, core.slice.Slice.get, atOld, atNew, opened, host]

/-- A literal `send_written`. -/
theorem TcpSendWrittenCall.of_run (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {handle : sockets.TcpHandle} {count : Usize} {answer}
    (ran : sockets.tcp_data.TcpSockets.send_written tcp table handle count = ok (answer, after)) :
    TcpSendWrittenCall tcp table handle count answer after := by
  unfold sockets.tcp_data.TcpSockets.send_written at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .invalidHandle lookup
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of lookup
    obtain ⟨dropped, drop, cleared⟩ := tcpSockets_drop_room_at law selected
    simp only [tcpSockets_room_at_at selected, drop, Std.bind_ok, uncurry_apply_pair] at ran
    have epoch : dropped.epoch = table.epoch := by rw [cleared.frame]
    by_cases zero : count = 0#usize
    · rw [ite_eq_left zero] at ran
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .zero selected zero cleared
    · rw [ite_eq_right zero] at ran
      by_cases past : entry.room_epoch ≠ table.epoch ∨ entry.room.val < count.val
      · have cond : (entry.room_epoch != dropped.epoch || decide (count > entry.room)) = true := by
          rw [epoch]
          rcases past with stale | over
          · simp [stale]
          · have : count > entry.room := over
            simp [this]
        rw [ite_eq_left cond] at ran
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        exact .invalidCount selected zero past cleared
      · obtain ⟨same, fits⟩ := not_or.mp past
        have current : entry.room_epoch = table.epoch := not_not.mp same
        have cond : ¬ (entry.room_epoch != dropped.epoch || decide (count > entry.room)) = true := by
          have : ¬ count > entry.room := fits
          simp [epoch, current, this]
        rw [ite_eq_right cond, cleared.send_name selected rfl rfl] at ran
        obtain ⟨lookedUp, named, ran⟩ := Library.bind_ok_inv ran
        rcases tcpSockets_send_name_at selected named with rfl | ⟨connection, rfl, names⟩
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at ran
          obtain ⟨_, refusal, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, same, refusal⟩ := Library.bind_ok_inv refusal
          obtain rfl := Library.ok_inj same
          obtain rfl := Library.ok_inj refusal
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
          exact .noConnection selected zero current (Nat.not_lt.mp fits) named cleared
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
            sockets.tcp.TcpSockets.mark_input] at ran
          obtain ⟨⟨said, host⟩, called, ran⟩ := Library.bind_ok_inv ran
          have host' : dropped.host = table.host := by rw [cleared.frame]
          have now' : dropped.now = table.now := by rw [cleared.frame]
          rw [host', now'] at called
          have shape : answer = tcpWrittenAnswer said ∧
              after = { dropped with host := host, due_at := 0#u64, input := true, touched := true } := by
            cases said <;>
            · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
              exact ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := shape
          refine .called selected zero current (Nat.not_lt.mp fits) names called ?_ ?_
          · rw [cleared.frame]
          · exact cleared.frame ▸ cleared

/-- A refused handle returns the same table, for every count. -/
theorem tcpSockets_send_written_invalid_handle {table : TcpSocks} {handle : sockets.TcpHandle} (count : Usize)
    (refused : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
    sockets.tcp_data.TcpSockets.send_written tcp table handle count = ok (.Err .InvalidHandle, table) := by
  unfold sockets.tcp_data.TcpSockets.send_written
  simp only [refused, Std.bind_ok]

/-- Zero answers `Ok` on every selected entry, stale room or none, and gives the room up. -/
theorem tcpSockets_send_written_zero (law : SliceLawful EntriesRef EntriesMut) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (selected : TcpEntryAt tcp table handle slot entry) :
    ∃ after, sockets.tcp_data.TcpSockets.send_written tcp table handle 0#usize = ok (.Ok (), after) ∧
      TcpEntryWritten tcp table after slot entry { entry with room := 0#usize } := by
  obtain ⟨after, drop, cleared⟩ := tcpSockets_drop_room_at law selected
  refine ⟨after, ?_, cleared⟩
  unfold sockets.tcp_data.TcpSockets.send_written
  simp only [selected.selected, tcpSockets_room_at_at selected, drop, Std.bind_ok, uncurry_apply_pair,
    ↓reduceIte]

/-- A positive count with a stale room, or past the room, is refused, and the room is
given up too. -/
theorem tcpSockets_send_written_invalid_count (law : SliceLawful EntriesRef EntriesMut) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {count : Usize}
    (selected : TcpEntryAt tcp table handle slot entry) (positive : count ≠ 0#usize)
    (past : entry.room_epoch ≠ table.epoch ∨ entry.room.val < count.val) :
    ∃ after, sockets.tcp_data.TcpSockets.send_written tcp table handle count = ok (.Err .InvalidCount, after) ∧
      TcpEntryWritten tcp table after slot entry { entry with room := 0#usize } := by
  obtain ⟨after, drop, cleared⟩ := tcpSockets_drop_room_at law selected
  refine ⟨after, ?_, cleared⟩
  have epoch : after.epoch = table.epoch := by rw [cleared.frame]
  have cond : (entry.room_epoch != after.epoch || decide (count > entry.room)) = true := by
    rw [epoch]
    rcases past with stale | over
    · simp [stale]
    · have : count > entry.room := over
      simp [this]
  unfold sockets.tcp_data.TcpSockets.send_written
  simp only [selected.selected, tcpSockets_room_at_at selected, drop, Std.bind_ok, uncurry_apply_pair]
  rw [ite_eq_right positive, ite_eq_left cond]

/-- A selected entry with no room refuses every positive count. -/
theorem tcpSockets_send_written_no_room (law : SliceLawful EntriesRef EntriesMut) {table : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {count : Usize}
    (selected : TcpEntryAt tcp table handle slot entry) (positive : count ≠ 0#usize)
    (none : entry.room = 0#usize) :
    ∃ after, sockets.tcp_data.TcpSockets.send_written tcp table handle count =
      ok (.Err .InvalidCount, after) := by
  have over : entry.room.val < count.val := by
    rw [none]
    exact Nat.pos_of_ne_zero fun zero => positive (UScalar.eq_of_val_eq zero)
  obtain ⟨after, ran, _⟩ := tcpSockets_send_written_invalid_count law selected positive (.inr over)
  exact ⟨after, ran⟩

/-- Whatever a call answered, the next positive count from the same handle is refused:
by the handle as before, or for want of a room. -/
theorem TcpSendWrittenCall.spent (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {count next : Usize} {answer} (positive : next ≠ 0#usize)
    (call : TcpSendWrittenCall tcp before handle count answer after) :
    (answer = .Err .InvalidHandle ∧ after = before ∧
      sockets.tcp_data.TcpSockets.send_written tcp after handle next = ok (.Err .InvalidHandle, after)) ∨
    ∃ last, sockets.tcp_data.TcpSockets.send_written tcp after handle next = ok (.Err .InvalidCount, last) := by
  cases call with
  | invalidHandle refused => exact .inl ⟨rfl, rfl, tcpSockets_send_written_invalid_handle next refused⟩
  | zero selected _ cleared | invalidCount selected _ _ cleared
  | noConnection selected _ _ _ _ cleared =>
    exact .inr (tcpSockets_send_written_no_room law (cleared.selects selected rfl) positive rfl)
  | called selected _ _ _ _ _ left cleared =>
    have at_ := cleared.selects selected rfl
    refine .inr (tcpSockets_send_written_no_room law (slot := _) (entry := _)
      ⟨?_, at_.row, at_.read, at_.tag⟩ positive rfl)
    exact at_.selected

end StackGlue.Poll
