import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Sockets.Answers
import StackProofs.Effect.Sockets.Close
import StackProofs.Effect.Sockets.TcpAdd
import StackProofs.Effect.Sockets.TcpGrow
import TcpLayer.Top.Calls.MemoryMut
import TcpLayer.Top.Wake.IdleGrown
import StackProofs.Effect.Sockets.TcpMarkInput
import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Lemmas.TcpSettleAsked
import StackProofs.Effect.Sockets.TcpConsume
import StackProofs.Effect.Sockets.TcpPeekSlice
import StackProofs.Effect.Sockets.TcpReadInto
import CoreProofs.Lemmas.Loop.Admissible
import FictionetStack.Groups.sockets_tcp_TcpSockets_finish_open
import FictionetStack.Groups.sockets_tcp_TcpSockets_free_if_settled
import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_tcp_TcpSockets_give_changed
import FictionetStack.Groups.sockets_tcp_TcpSockets_give_each
import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
import FictionetStack.Groups.sockets_tcp_TcpSockets_release
import FictionetStack.Groups.sockets_tcp_TcpSockets_remove
import FictionetStack.Groups.sockets_tcp_OptionsError
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort_before_open
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_connect
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_drop_room
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen
import FictionetStack.Groups.sockets_tcp_ListenError
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_active
import FictionetStack.Groups.sockets_tcp_calls_Active
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_passive
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_refused
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_retry_ephemeral_loop
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_take_abandoned
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_take_icmp_error
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_room
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_written
import FictionetStack.Groups.sockets_tcp_TcpOptions

/-! # What a call of the TCP table keeps

No call of the application moves the table's clock (`now` in `crates/stack/src/sockets/tcp.rs`) or takes back its marks
`touched` and `pending`, and one that gives the
TCP layer work marks the table, so that TCP is asked at the next poll (`TableKept`). The TCP layer is not opened:
what its calls leave of an idle host is read from its Top (`TcpTop.IdleUntil`).

`<function>_leaves`: from a table that keeps `N`, every table an answer of the function holds keeps `N`. A
function that marks the table asks only for the clock and the marks. `mark_input`, `pull_reports`, `close`,
`read_into`, `peek_slice` and `consume` are read from their effect statements (`StackEffect`); the other bodies are the stack's own translated
functions, walked by `table_run`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Kept

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
variable {s N : sockets.tcp.TcpSockets TM TE B G C O}

/-- `mark_input` writes three marks. -/
theorem mark_input_leaves (marks : MarksKept N s) :
    Answers (sockets.tcp.TcpSockets.mark_input tcp s) (fun r => TableKept tcp N r) := by
  rw [StackEffect.tcpSockets_mark_input_eq]
  exact Answers.ok_of (.due (.of_touched marks rfl) rfl)

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine mark_input_leaves ?_); table_same)

/-- What runs after `mark_input` runs on the marked table. -/
theorem mark_input_then {α : Type} {g : _ → Result α} {Q : α → Prop}
    (rest : Answers (g { s with due_at := 0#u64, input := true, touched := true }) Q) :
    Answers (Std.bind (sockets.tcp.TcpSockets.mark_input tcp s) g) Q := by
  rw [StackEffect.tcpSockets_mark_input_eq, Std.bind_ok]
  exact rest

macro_rules | `(tactic| table_known) => `(tactic| with_reducible refine mark_input_then ?_)

/-- `drop_room` writes one entry. -/
theorem drop_room_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.drop_room tcp s x1) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp_calls.TcpSockets.drop_room
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine drop_room_leaves ?_); table_same)

/-- `pull_reports` takes the layer's reports. -/
theorem pull_reports_leaves {now : U64} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.pull_reports tcp s now) (fun r => TableKept tcp N r.2) := by
  rintro ⟨more, b⟩ ran
  have taken := StackEffect.tcpSockets_pull_reports_taken ran
  obtain ⟨-, due, marks⟩ := reports_taken_keep (I := fun _ => True) (fun _ _ => trivial) taken trivial
  exact ⟨kept.marks.trans marks, kept.2.imp due.trans fun ⟨same, idle⟩ => ⟨due.trans same, fun laws memory wake was =>
    (reports_taken_keep (I := (TcpTop.IdleUntil _ · wake)) (fun idle pull => idle.pull laws pull) taken
      (idle laws memory wake was)).1⟩⟩

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine pull_reports_leaves ?_); table_same)

/-- `close`: the layer's CLOSE, after the room a `send_room` gave is taken back. -/
theorem close_leaves {h : sockets.TcpHandle} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.close tcp s h) (fun r => TableKept tcp N r.2) := by
  rintro ⟨answer, next⟩ ran
  cases StackEffect.close_to_run ran with
  | stale => exact kept
  | gone _ drop close left =>
    exact (drop_room_leaves kept _ drop).host fun laws _ _ idle => idle.close_at laws close (by rintro rfl; exact left)
  | taken _ drop => exact .due (.of_touched (drop_room_leaves kept _ drop).marks rfl) rfl

/-- `give` hands the layer one setting. -/
theorem give_leaves {x1 x2} (marks : MarksKept N s) :
    Answers (sockets.tcp.TcpSockets.give tcp s x1 x2) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp.TcpSockets.give
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine give_leaves ?_); table_same)

/-- `give_each` hands the layer the settings that changed. -/
theorem give_each_leaves {x1 x2 x3} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.give_each tcp s x1 x2 x3) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp.TcpSockets.give_each
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine give_each_leaves ?_); table_same)

/-- `give_changed` hands the layer settings, when any changed. -/
theorem give_changed_leaves {x1 x2 x3} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.give_changed tcp s x1 x2 x3) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp.TcpSockets.give_changed
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine give_changed_leaves ?_); table_same)

/-- `finish_open` writes the entry of a socket that opened and hands the layer its settings. -/
theorem finish_open_leaves {x1 x2 x3} (marks : MarksKept N s) :
    Answers (sockets.tcp.TcpSockets.finish_open tcp s x1 x2 x3) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp.TcpSockets.finish_open
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine finish_open_leaves ?_); table_same)

/-- `open_refused` takes the layer's reports and asks once more, when the layer had no room. -/
theorem open_refused_leaves {x1 x2} (kept : TableKept tcp N s) (quiet : QuietRefusal tcp x1) :
    Answers (sockets.tcp_calls.TcpSockets.open_refused tcp s x1 x2) (fun r => OpenKept tcp N r) := by
  unfold sockets.tcp_calls.TcpSockets.open_refused
  table_run tcp N
  all_goals exact TableKept.host ‹_› fun laws _ _ idle => quiet laws idle ‹_› (by nofun)

/-- `open_passive`: the layer's passive OPEN. -/
theorem open_passive_leaves {x1 x2 x3} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.open_passive tcp s x1 x2 x3) (fun r => OpenKept tcp N r) := by
  have quiet : QuietRefusal tcp (.OpenPassive x1 x2 x3) := fun laws idle => idle.open_passive laws
  unfold sockets.tcp_calls.TcpSockets.open_passive
  table_run tcp N
  all_goals first
    | exact kept.host fun laws _ _ idle => quiet laws idle ‹_› (by nofun)
    | exact open_refused_leaves (kept.host fun laws _ _ idle => quiet laws idle ‹_› (by nofun)) quiet

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine open_passive_leaves ?_); table_same)

/-- An ABORT that does not mark the table was refused. -/
theorem abort_unmarked {at_ : Usize} {said : Option Bool} {host host' : fictionet_layer_tcp.Tcp TM B G C O} {marks : Bool}
    (kept : TableKept tcp N s)
    (read : (match said with | none => ok (host, false) | some did => ok (host, did)) = ok (host', marks))
    (run : fictionet_layer_tcp.stream.Tcp.abort_at tcp.fictionet_layer_tcpmemoryMemoryInst s.host s.now at_ =
      ok (said, host))
    (unmarked : ¬ marks = true) : TableKept tcp N { s with host := host' } := by
  obtain ⟨rfl, same⟩ : host = host' ∧ said ≠ some true := by
    rcases said with _ | _ | _ <;> simp_all
  exact kept.host fun laws _ _ idle => idle.abort_at laws run same

/-- `abort_before_open`: the layer's ABORT of the row. -/
theorem abort_before_open_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.abort_before_open tcp s x1) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open
  table_run tcp N
  all_goals exact abort_unmarked ‹_› ‹_› ‹_› ‹_›

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine abort_before_open_leaves ?_); table_same)

/-- `listen_after_time_wait` opens a row again that was in TIME-WAIT. -/
theorem listen_after_time_wait_leaves {x1 x2 x3} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp s x1 x2 x3) (fun r => OpenKept tcp N r) := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine listen_after_time_wait_leaves ?_); table_same)

/-- `listen`. -/
theorem listen_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.listen tcp s x1 x2) (fun r => TableKept tcp N r.2) := by
  unfold sockets.tcp_calls.TcpSockets.listen
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine listen_leaves ?_); table_same)

/-- `open_active_once`: the layer's active OPEN. -/
theorem open_active_once_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.open_active_once tcp s x1 x2) (fun r => OpenKept tcp N r) := by
  have quiet {row la lp ra rp} : QuietRefusal tcp (.OpenActive row la lp ra rp) := fun laws idle => idle.open_active laws
  unfold sockets.tcp_calls.TcpSockets.open_active_once
  table_run tcp N
  all_goals first
    | exact kept.host fun laws _ _ idle => quiet laws idle ‹_› (by nofun)
    | exact open_refused_leaves (kept.host fun laws _ _ idle => quiet laws idle ‹_› (by nofun)) quiet

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine open_active_once_leaves ?_); table_same)

/-- What one try of `retry_ephemeral_loop` leaves: the answer it returns, or a table to try again on. -/
theorem retry_leaves {said said' : core.result.Result fictionet_interface_streams.tcp.TcpName
      fictionet_interface_streams.tcp.TcpError} {t : sockets.tcp.TcpSockets TM TE B G C O} {more : _ → Result Bool}
    {again : Bool} (left : OpenKept tcp N (said, s))
    (read : (match (generalizing := false) said with
      | .Ok _ => ok (s, said, false)
      | .Err why => do let again ← more why; ok (s, said, again)) = ok (t, said', again)) :
    OpenKept tcp N (said', t) ∧ (again = true → TableKept tcp N t) := by
  rcases said with _ | why
  · cases Library.ok_inj read
    exact ⟨left, nofun⟩
  · obtain ⟨_, -, read⟩ := Library.bind_ok_inv read
    cases Library.ok_inj read
    exact ⟨left, fun _ => left⟩

/-- `retry_ephemeral_loop` opens from the next ports in turn. -/
theorem retry_ephemeral_loop_leaves {i : Usize} :
    ∀ (s : sockets.tcp.TcpSockets TM TE B G C O) ends tries (r : _ × sockets.tcp.TcpSockets TM TE B G C O),
      sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp s i ends tries = ok r → TableKept tcp N s → OpenKept tcp N r := by
  apply sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.fixpoint_induct tcp i
    (motive := fun loop => ∀ s ends tries (r : _ × sockets.tcp.TcpSockets TM TE B G C O), loop s ends tries = ok r → TableKept tcp N s → OpenKept tcp N r)
  · exact Loop.answers_admissible3 _
  · intro loop ih s ends tries r run kept
    have again : ∀ (s : sockets.tcp.TcpSockets TM TE B G C O) ends tries, TableKept tcp N s →
        Answers (loop s ends tries) (fun (r : _ × sockets.tcp.TcpSockets TM TE B G C O) => OpenKept tcp N r) :=
      fun s ends tries kept r run => ih s ends tries r run kept
    revert r
    show Answers _ (fun (r : _ × sockets.tcp.TcpSockets TM TE B G C O) => OpenKept tcp N r)
    table_run tcp N
    all_goals first
      | exact (retry_leaves ‹_› ‹_›).1
      | exact again _ _ _ ((retry_leaves ‹_› ‹_›).2 ‹_›)

/-- `retry_ephemeral`. -/
theorem retry_ephemeral_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.retry_ephemeral tcp s x1 x2) (fun r => OpenKept tcp N r) := by
  intro r run
  exact retry_ephemeral_loop_leaves _ _ _ r run kept

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine retry_ephemeral_leaves ?_); table_same)

/-- `open_active`. -/
theorem open_active_leaves {x1 x2 x3} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.open_active tcp s x1 x2 x3) (fun r => OpenKept tcp N r) := by
  unfold sockets.tcp_calls.TcpSockets.open_active
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine open_active_leaves ?_); table_same)

-- `connect` tells the host the MTU of the device before it opens.
macro_rules
  | `(tactic| table_same) => `(tactic| exact TableKept.host ‹_› fun _ _ _ idle => idle.set_device_mtu ‹_›)

/-- `connect`. -/
theorem connect_leaves {im : IpMemory} {x1} {x2 : ifaceOn! lm im} {x3 x4} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem s x1 x2 x3 x4) (fun r => TableKept tcp N r.2.1) := by
  unfold sockets.tcp_calls.TcpSockets.connect
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine connect_leaves ?_); table_same)

/-- `abort`. -/
theorem abort_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.abort tcp s x1) (fun r => TableKept tcp N r.2) := by
  unfold sockets.tcp_calls.TcpSockets.abort
  table_run tcp N
  all_goals exact abort_unmarked ‹_› ‹_› ‹_› ‹_›

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine abort_leaves ?_); table_same)

/-- `set_options`. -/
theorem set_options_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.set_options tcp s x1 x2) (fun r => TableKept tcp N r.2) := by
  unfold sockets.tcp.TcpSockets.set_options
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine set_options_leaves ?_); table_same)

/-- `take_icmp_error` empties one field of an entry. -/
theorem take_icmp_error_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.take_icmp_error tcp s x1) (fun r => TableKept tcp N r.2) := by
  unfold sockets.tcp_calls.TcpSockets.take_icmp_error
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine take_icmp_error_leaves ?_); table_same)

/-- `take_abandoned` empties one field of an entry. -/
theorem take_abandoned_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_calls.TcpSockets.take_abandoned tcp s x1) (fun r => TableKept tcp N r.2) := by
  unfold sockets.tcp_calls.TcpSockets.take_abandoned
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine take_abandoned_leaves ?_); table_same)

/-- `send_slice`. -/
theorem send_slice_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_data.TcpSockets.send_slice tcp s x1 x2) (fun r => TableKept tcp N r.2) := by
  unfold sockets.tcp_data.TcpSockets.send_slice
  table_run tcp N
  all_goals exact TableKept.host ‹_› fun laws _ _ idle => idle.write_send_at laws ‹_› (by simp_all)

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine send_slice_leaves ?_); table_same)

/-- `send_room`: the table as it is when the loan ends, whatever the caller left in the room. -/
theorem send_room_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_data.TcpSockets.send_room tcp s x1) (fun r => ∀ written, TableKept tcp N (r.2 written)) := by
  unfold sockets.tcp_data.TcpSockets.send_room
  table_run tcp N
  all_goals first
    | exact fun _ => kept
    | exact fun _ => kept.host fun laws _ _ idle => idle.send_room laws ‹_› _
    | exact fun _ =>
        ⟨.of_touched (was := s.touched) kept.marks rfl, (kept.host fun laws _ _ idle => idle.send_room laws ‹_› _).2⟩

/-- `send_written`. -/
theorem send_written_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_data.TcpSockets.send_written tcp s x1 x2) (fun r => TableKept tcp N r.2) := by
  unfold sockets.tcp_data.TcpSockets.send_written
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine send_written_leaves ?_); table_same)

/-- `read_into`. -/
theorem read_into_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_data.TcpSockets.read_into tcp s x1 x2) (fun r => TableKept tcp N r.2.1) := by
  rintro ⟨_, _, _⟩ ran
  cases tcpSockets_read_into_effect.mp ran with
  | refused read => exact kept.host fun laws _ _ idle => idle.read_recv_at laws read nofun
  | @given _ _ owes _ _ mid read _ lowered =>
    obtain ⟨_, rfl⟩ : ∃ entries, mid = { s with entries } := by
      split at lowered
      · exact ⟨_, lowered.frame⟩
      · exact ⟨_, lowered⟩
    cases owes with
    | false => exact kept.host fun laws _ _ idle => idle.read_recv_at laws read nofun
    | true => exact .due (.of_touched kept.marks rfl) rfl

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine read_into_leaves ?_); table_same)

/-- `recv_slice`. -/
theorem recv_slice_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_data.TcpSockets.recv_slice tcp s x1 x2) (fun r => TableKept tcp N r.2.1) := by
  unfold sockets.tcp_data.TcpSockets.recv_slice
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine recv_slice_leaves ?_); table_same)

/-- `peek_slice` writes at most one entry. -/
theorem peek_slice_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_data.TcpSockets.peek_slice tcp s x1 x2) (fun r => TableKept tcp N r.2.1) := by
  rintro ⟨_, _, _⟩ ran
  obtain rfl | ⟨_, _, rfl | ⟨_, _, _, _, _, _, _, rfl⟩⟩ := (tcpSockets_peek_slice_effect.mp ran).moved <;> exact kept

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine peek_slice_leaves ?_); table_same)

/-- `consume`. -/
theorem consume_leaves {x1 x2} (kept : TableKept tcp N s) :
    Answers (sockets.tcp_data.TcpSockets.consume tcp s x1 x2) (fun r => TableKept tcp N r.2) := by
  rintro ⟨_, _⟩ ran
  cases tcpSockets_consume_effect.mp ran with
  | taken _ _ _ _ _ _ _ written =>
    obtain ⟨_, _, _, rfl⟩ := written
    exact .due (.of_touched kept.marks rfl) rfl
  | _ => exact kept

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine consume_leaves ?_); table_same)

/-- A row that gets memory keeps an idle host idle. -/
private theorem idle_fitted (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : TcpMemoryLaws tcp) {host next : fictionet_layer_tcp.Tcp TM B G C O} {at_ : Usize} {places found}
    (fitted : TcpRowFitted tcp host at_ places found next) {wake : U64}
    (idle : TcpTop.IdleUntil tcp.fictionet_layer_tcpmemoryMemoryInst host wake) :
    TcpTop.IdleUntil tcp.fictionet_layer_tcpmemoryMemoryInst next wake := by
  obtain ⟨_, _, brought, same, -⟩ := memory.rowMemory host.rows places
  have rows {rows} (is : rows = _) : TcpTop.IdleUntil tcp.fictionet_layer_tcpmemoryMemoryInst { host with rows } wake :=
    idle.of_rows_agree (is ▸ same)
  cases fitted with
  | refused refused => exact rows (Library.ok_pair_inj (refused.symm.trans brought)).2
  | @fits new _ _ _ given refit =>
    exact (rows (Library.ok_pair_inj (given.symm.trans brought)).2).settle laws (memoryOf := fun _ => some new)
      (sizes := some ⟨0#usize, 0#usize, 0#usize, 0#usize⟩) refit

/-- `name` takes one entry. -/
theorem name_leaves {at_} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.name tcp s at_) (fun r => TableKept tcp N r.2) := by
  unfold sockets.tcp.TcpSockets.name
  table_run tcp N

/-- A row that `grow` puts after the others is idle. -/
theorem grow_leaves (gives : tcp.AT_OPEN = ok true) (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.grow tcp s) (fun r => TableKept tcp N r.2) := by
  rintro ⟨_, larger⟩ run
  have ran := run
  unfold sockets.tcp.TcpSockets.grow at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  dsimp only at ran
  split at ran
  · simp only [TcpTop.memory_mut_eq, Std.bind_ok, uncurry_apply_pair] at ran
    obtain ⟨⟨_, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    exact kept.host fun laws memory _ idle =>
      have ⟨_, _, grown, without⟩ := (tcpSockets_grown laws.rows memory gives run).storage.rows
      idle.grown laws grown without
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    exact kept

/-- `add` may make a row, and gives one its memory. It gives TCP no work. -/
theorem add_leaves {buffers} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.add tcp s buffers) (fun r => TableKept tcp N r.2) := by
  rintro ⟨_, after⟩ ran
  obtain ⟨_, found, mid, looked, last⟩ := tcpSockets_add_ran ran
  suffices TableKept tcp N mid by
    cases found with
    | none => rw [last.2]; exact this
    | some _ => exact name_leaves this _ last
  cases looked with
  | kept => exact kept
  | free _ _ _ _ fitted => exact kept.host fun laws memory _ => idle_fitted laws memory fitted
  | full gives _ _ grow => exact grow_leaves gives kept _ grow
  | made gives _ _ grow _ fitted => exact (grow_leaves gives kept _ grow).host fun laws memory _ => idle_fitted laws memory fitted

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine add_leaves ?_); table_same)

/-- `leave` marks an entry as leaving. -/
theorem leave_leaves {x1} (marks : MarksKept N s) :
    Answers (sockets.tcp.TcpSockets.leave tcp s x1) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp.TcpSockets.leave
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine leave_leaves ?_); table_same)

/-- `settle` has the layer let go of a row that is over. -/
theorem settle_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.settle tcp s x1) (fun r => TableKept tcp N r.2) := by
  rintro ⟨_, _⟩ ran
  obtain ⟨_, settled, rfl⟩ := StackEffect.tcpSockets_settle_iff.mp ran
  exact kept.host fun laws memory _ idle => settled.keep (I := (TcpTop.IdleUntil _ · _)) memory (fun idle _ run => idle.settle laws run) idle

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine settle_leaves ?_); table_same)

/-- `give_memory_back` settles the row with memory that has no place. -/
theorem give_memory_back_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.give_memory_back tcp s x1) (fun r => TableKept tcp N r) := by
  intro _ ran
  obtain ⟨_, back, rfl⟩ := StackEffect.tcpSockets_give_memory_back_iff.mp ran
  exact kept.host fun laws memory _ idle => back.keep (I := (TcpTop.IdleUntil _ · _)) memory (fun idle _ run => idle.settle laws run) idle

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine give_memory_back_leaves ?_); table_same)

/-- `free_if_settled` frees the entry of a row the layer has settled. -/
theorem free_if_settled_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.free_if_settled tcp s x1) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp.TcpSockets.free_if_settled
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine free_if_settled_leaves ?_); table_same)

/-- `remove`: the layer's ABORT, then the entry leaves. -/
theorem remove_leaves {x1} (marks : MarksKept N s) :
    Answers (sockets.tcp.TcpSockets.remove tcp s x1) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp.TcpSockets.remove
  table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine remove_leaves ?_); table_same)

/-- `release`: the layer's RELEASE, then the entry leaves. -/
theorem release_leaves {x1} (kept : TableKept tcp N s) :
    Answers (sockets.tcp.TcpSockets.release tcp s x1) (fun r => TableKept tcp N r) := by
  unfold sockets.tcp.TcpSockets.release
  refine Answers.bind (Answers.ran _) fun _ _ => Answers.bind (P := fun r => MarksKept N r.1) ?_ fun _ _ => ?_
  all_goals table_run tcp N

macro_rules | `(tactic| table_known) => `(tactic| (with_reducible refine release_leaves ?_); table_same)

end StackEffect.Kept
