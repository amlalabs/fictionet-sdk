import StackProofs.Effect.Sockets.Answers
import StackProofs.Effect.Sockets.Close
import StackProofs.Effect.Sockets.TcpMarkInput
import StackProofs.Effect.Sockets.TcpPullReports
import CoreProofs.Lemmas.Loop.Admissible
import FictionetStack.Groups.sockets_tcp_TcpSockets_add_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_finish_open
import FictionetStack.Groups.sockets_tcp_TcpSockets_free_if_settled
import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_tcp_TcpSockets_give_changed
import FictionetStack.Groups.sockets_tcp_TcpSockets_give_each
import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
import FictionetStack.Groups.sockets_tcp_TcpSockets_release
import FictionetStack.Groups.sockets_tcp_TcpSockets_remove
import FictionetStack.Groups.sockets_tcp_TcpSockets_set_options
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort_before_open
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_connect
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_drop_room
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen_after_time_wait
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_active
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_active_once
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_passive
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_refused
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_retry_ephemeral_loop
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_take_abandoned
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_take_icmp_error
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_consume
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_none
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_room
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_written

/-! # No call of the TCP table moves its clock or takes a mark back

`now` is the TCP table's clock (`stack/src/sockets/tcp.rs`, `pub(crate) now: u64`): the time its socket calls
give the TCP layer. Every function of the table a socket call runs gives back a table with the clock it was
given. The TCP layer is not opened: a layer call gives back the layer's own state, which the table keeps in
`host`, a field beside `now`.

`<function>_leaves`: from a table that is `MarksKept` from `o`, every table an answer of the function holds is too: it
has the clock of `o`, and the marks `touched` and `pending` where `o` has them. `mark_input`, `pull_reports` and `close` are read from their effect statements (`StackEffect`); the
other bodies are the stack's own translated functions, walked by `clock_run`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect.ClockKept

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
variable {s : sockets.tcp.TcpSockets TM TE B G C O} {o : sockets.tcp.TcpSockets TM TE B G C O}

/-- `mark_input` writes three marks. -/
theorem mark_input_leaves (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.mark_input tcp s) (fun r => MarksKept o r) := by
  rw [StackEffect.tcpSockets_mark_input_eq]
  exact Answers.ok_of (.of_touched at_ rfl)

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine mark_input_leaves ?_); clock_same)

/-- `drop_room` writes one entry. -/
theorem drop_room_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.drop_room tcp s x1) (fun r => MarksKept o r) := by
  unfold sockets.tcp_calls.TcpSockets.drop_room
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine drop_room_leaves ?_); clock_same)

/-- One pull of the layer's reports puts the layer back and keeps a report in an entry. -/
theorem pull_one_kept {b : sockets.tcp.TcpSockets TM TE B G C O} {now : U64} {more : Bool}
    (ran : sockets.tcp.TcpSockets.pull_one tcp s now = ok (more, b)) : MarksKept s b := by
  obtain ⟨pulled, host, -, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp ran
  rcases pulled with notice | _ | _
  all_goals try rcases notice with _ | report | _
  all_goals first
    | (obtain ⟨-, rfl⟩ := told; exact .refl s)
    | (obtain ⟨-, keep⟩ := told
       obtain ⟨_, _, -, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp keep
       exact .refl s)

/-- The pulls of a run that takes every report. -/
theorem reports_taken_kept {b : sockets.tcp.TcpSockets TM TE B G C O} {now : U64}
    (taken : StackEffect.ReportsTaken tcp now s b) : MarksKept s b := by
  induction taken with
  | last none_ => exact pull_one_kept none_
  | more one _ ih => exact (pull_one_kept one).trans ih

/-- `pull_reports` takes the layer's reports. -/
theorem pull_reports_leaves {now : U64} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.pull_reports tcp s now) (fun r => MarksKept o r.2) := by
  rintro ⟨more, b⟩ ran
  exact at_.trans (reports_taken_kept (StackEffect.tcpSockets_pull_reports_taken ran))

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine pull_reports_leaves ?_); clock_same)

/-- `close`: the layer's CLOSE, after the room a `send_room` gave is taken back. -/
theorem close_leaves {h : sockets.TcpHandle} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.close tcp s h) (fun r => MarksKept o r.2) := by
  rintro ⟨answer, next⟩ ran
  cases StackEffect.close_to_run ran with
  | stale => exact at_
  | gone _ drop | taken _ drop =>
    have kept := (drop_room_leaves at_).of_run drop
    clock_same

/-- `give` hands the layer one setting. -/
theorem give_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.give tcp s x1 x2) (fun r => MarksKept o r) := by
  unfold sockets.tcp.TcpSockets.give
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine give_leaves ?_); clock_same)

/-- `give_each` hands the layer the settings that changed. -/
theorem give_each_leaves {x1 x2 x3} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.give_each tcp s x1 x2 x3) (fun r => MarksKept o r) := by
  unfold sockets.tcp.TcpSockets.give_each
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine give_each_leaves ?_); clock_same)

/-- `give_changed` hands the layer settings, when any changed. -/
theorem give_changed_leaves {x1 x2 x3} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.give_changed tcp s x1 x2 x3) (fun r => MarksKept o r) := by
  unfold sockets.tcp.TcpSockets.give_changed
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine give_changed_leaves ?_); clock_same)

/-- `finish_open` writes the entry of a socket that opened and hands the layer its settings. -/
theorem finish_open_leaves {x1 x2 x3} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.finish_open tcp s x1 x2 x3) (fun r => MarksKept o r) := by
  unfold sockets.tcp.TcpSockets.finish_open
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine finish_open_leaves ?_); clock_same)

/-- `open_refused` takes the layer's reports and asks once more, when the layer had no room. -/
theorem open_refused_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.open_refused tcp s x1 x2) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.open_refused
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine open_refused_leaves ?_); clock_same)

/-- `open_passive`: the layer's passive OPEN. -/
theorem open_passive_leaves {x1 x2 x3} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.open_passive tcp s x1 x2 x3) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.open_passive
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine open_passive_leaves ?_); clock_same)

/-- `abort_before_open`: the layer's ABORT of the row. -/
theorem abort_before_open_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.abort_before_open tcp s x1) (fun r => MarksKept o r) := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine abort_before_open_leaves ?_); clock_same)

/-- `listen_after_time_wait` opens a row again that was in TIME-WAIT. -/
theorem listen_after_time_wait_leaves {x1 x2 x3} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp s x1 x2 x3) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine listen_after_time_wait_leaves ?_); clock_same)

/-- `listen`. -/
theorem listen_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.listen tcp s x1 x2) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.listen
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine listen_leaves ?_); clock_same)

/-- `open_active_once`: the layer's active OPEN. -/
theorem open_active_once_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.open_active_once tcp s x1 x2) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.open_active_once
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine open_active_once_leaves ?_); clock_same)

/-- `retry_ephemeral_loop` opens from the next ports in turn. -/
theorem retry_ephemeral_loop_kept {i : Usize} :
    ∀ (s : sockets.tcp.TcpSockets TM TE B G C O) ends tries (r : _ × sockets.tcp.TcpSockets TM TE B G C O),
      sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp s i ends tries = ok r → MarksKept o s → MarksKept o r.2 := by
  apply sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.fixpoint_induct tcp i
    (motive := fun loop => ∀ s ends tries (r : _ × sockets.tcp.TcpSockets TM TE B G C O), loop s ends tries = ok r → MarksKept o s → MarksKept o r.2)
  · exact Loop.answers_admissible3 _
  · intro loop ih s ends tries r run at_
    have again : ∀ (s : sockets.tcp.TcpSockets TM TE B G C O) ends tries, MarksKept o s →
        Answers (loop s ends tries) (fun (r : _ × sockets.tcp.TcpSockets TM TE B G C O) => MarksKept o r.2) :=
      fun s ends tries at_ r run => ih s ends tries r run at_
    revert r
    show Answers _ (fun (r : _ × sockets.tcp.TcpSockets TM TE B G C O) => MarksKept o r.2)
    clock_run o
    all_goals exact again _ _ _ (by clock_same)

/-- `retry_ephemeral`. -/
theorem retry_ephemeral_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.retry_ephemeral tcp s x1 x2) (fun r => MarksKept o r.2) := by
  intro r run
  exact retry_ephemeral_loop_kept _ _ _ r run at_

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine retry_ephemeral_leaves ?_); clock_same)

/-- `open_active`. -/
theorem open_active_leaves {x1 x2 x3} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.open_active tcp s x1 x2 x3) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.open_active
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine open_active_leaves ?_); clock_same)

/-- `connect`. -/
theorem connect_leaves {x1 x2 x3 x4} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.connect tcp s x1 x2 x3 x4) (fun r => MarksKept o r.2.1) := by
  unfold sockets.tcp_calls.TcpSockets.connect
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine connect_leaves ?_); clock_same)

/-- `abort`. -/
theorem abort_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.abort tcp s x1) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.abort
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine abort_leaves ?_); clock_same)

/-- `set_options`. -/
theorem set_options_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.set_options tcp s x1 x2) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp.TcpSockets.set_options
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine set_options_leaves ?_); clock_same)

/-- `take_icmp_error` empties one field of an entry. -/
theorem take_icmp_error_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.take_icmp_error tcp s x1) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.take_icmp_error
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine take_icmp_error_leaves ?_); clock_same)

/-- `take_abandoned` empties one field of an entry. -/
theorem take_abandoned_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp_calls.TcpSockets.take_abandoned tcp s x1) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_calls.TcpSockets.take_abandoned
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine take_abandoned_leaves ?_); clock_same)

/-- `send_slice`. -/
theorem send_slice_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_data.TcpSockets.send_slice tcp s x1 x2) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_data.TcpSockets.send_slice
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine send_slice_leaves ?_); clock_same)

/-- `send_room`: the table as it is when the loan ends, whatever the caller left in the room. -/
theorem send_room_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp_data.TcpSockets.send_room tcp s x1) (fun r => ∀ written, MarksKept o (r.2 written)) := by
  unfold sockets.tcp_data.TcpSockets.send_room
  clock_run o

/-- `send_written`. -/
theorem send_written_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_data.TcpSockets.send_written tcp s x1 x2) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_data.TcpSockets.send_written
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine send_written_leaves ?_); clock_same)

/-- `read_into`. -/
theorem read_into_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_data.TcpSockets.read_into tcp s x1 x2) (fun r => MarksKept o r.2.1) := by
  unfold sockets.tcp_data.TcpSockets.read_into
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine read_into_leaves ?_); clock_same)

/-- `recv_none`. -/
theorem recv_none_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_data.TcpSockets.recv_none tcp s x1 x2) (fun r => MarksKept o r.2.1) := by
  unfold sockets.tcp_data.TcpSockets.recv_none
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine recv_none_leaves ?_); clock_same)

/-- `recv_slice`. -/
theorem recv_slice_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_data.TcpSockets.recv_slice tcp s x1 x2) (fun r => MarksKept o r.2.1) := by
  unfold sockets.tcp_data.TcpSockets.recv_slice
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine recv_slice_leaves ?_); clock_same)

/-- `consume`. -/
theorem consume_leaves {x1 x2} (at_ : MarksKept o s) :
    Answers (sockets.tcp_data.TcpSockets.consume tcp s x1 x2) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp_data.TcpSockets.consume
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine consume_leaves ?_); clock_same)

/-- `add` takes a free entry. -/
theorem add_leaves (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.add tcp s) (fun r => MarksKept o r.2) := by
  unfold sockets.tcp.TcpSockets.add
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine add_leaves ?_); clock_same)

/-- `leave` marks an entry as leaving. -/
theorem leave_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.leave tcp s x1) (fun r => MarksKept o r) := by
  unfold sockets.tcp.TcpSockets.leave
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine leave_leaves ?_); clock_same)

/-- `free_if_settled` frees the entry of a row the layer has settled. -/
theorem free_if_settled_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.free_if_settled tcp s x1) (fun r => MarksKept o r) := by
  unfold sockets.tcp.TcpSockets.free_if_settled
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine free_if_settled_leaves ?_); clock_same)

/-- `remove`: the layer's ABORT, then the entry leaves. -/
theorem remove_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.remove tcp s x1) (fun r => MarksKept o r) := by
  unfold sockets.tcp.TcpSockets.remove
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine remove_leaves ?_); clock_same)

/-- `release`: the layer's RELEASE, then the entry leaves. -/
theorem release_leaves {x1} (at_ : MarksKept o s) :
    Answers (sockets.tcp.TcpSockets.release tcp s x1) (fun r => MarksKept o r) := by
  unfold sockets.tcp.TcpSockets.release
  clock_run o

macro_rules | `(tactic| clock_known) => `(tactic| (with_reducible refine release_leaves ?_); clock_same)

end StackEffect.ClockKept
