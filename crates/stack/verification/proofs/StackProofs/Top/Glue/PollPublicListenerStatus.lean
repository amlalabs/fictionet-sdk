import FictionetStack.Groups.sockets_listener_TcpSockets_listener_options
import FictionetStack.Groups.sockets_listener_TcpSockets_listener_status_loop
import StackProofs.Top.Glue.PollPublicNetListenerCases
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore

/-! # What `listener_status` and `listener_options` look at

`listener_options` looks for the first socket of the listener only. `listener_status` goes along the list of the
listener's sockets for the first in LISTEN or SYN-RECEIVED and gives its status. When it finds none, it gives that of the
first socket (crates/stack/src/sockets/listener.rs). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {table : sockets.tcp.TcpSockets TM TE B G C O}
  {h : sockets.TcpHandle} {status : sockets.tcp.TcpStatus}

/-- The state in a socket's status is the one `state_at` gives its row. -/
theorem tcp_status_state {row : Usize} (at_ : sockets.tcp.TcpSockets.row_of tcp table h = ok (.Ok row))
    (run : sockets.tcp.TcpSockets.status tcp table h = ok (.Ok status)) :
    sockets.tcp.TcpSockets.state_at tcp table row = ok status.state := by
  unfold sockets.tcp.TcpSockets.status at run
  simp only [at_, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
  obtain ⟨_, run, is⟩ := Library.bind_ok_inv run
  cases Library.ok_inj is
  unfold sockets.tcp.TcpSockets.status_at at run
  obtain ⟨state, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, layer⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, shown, _⟩, from_, run⟩ := Library.bind_ok_inv run
  have same : shown = state := by
    cases layer with
    | none =>
      obtain ⟨_, _, from_⟩ := Library.bind_ok_inv from_
      cases Library.ok_inj from_
      rfl
    | some _ =>
      obtain ⟨_, _, from_⟩ := Library.bind_ok_inv from_
      obtain ⟨_, _, from_⟩ := Library.bind_ok_inv from_
      cases Library.ok_inj from_
      rfl
  iterate 9 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact same ▸ read

/-- The socket behind one is the one its entry names. -/
theorem tcp_next_of {row : Usize} {entries : Slice sockets.TcpEntry} {entry : sockets.TcpEntry}
    (at_ : sockets.tcp.TcpSockets.row_of tcp table h = ok (.Ok row))
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries)
    (here : entries[row]? = some entry) : sockets.tcp_calls.TcpSockets.next_of tcp table h = ok entry.next := by
  unfold sockets.tcp_calls.TcpSockets.next_of
  simp only [at_, read, core.slice.Slice.get, here, Std.bind_ok]

/-- The options of a listener are read as long as its first socket, if it has one, is found. -/
theorem listener_options_run {listener : sockets.listener.Listening}
    {answer : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle}
    (run : sockets.listener.TcpSockets.listener_options tcp table listener = ok answer) :
    answer = .Ok listener.options ∧
        (∀ h, listener.first = some h → ∃ row, sockets.tcp.TcpSockets.row_of tcp table h = ok (.Ok row)) ∨
      answer = .Err () ∧ ∃ h, listener.first = some h ∧ sockets.tcp.TcpSockets.row_of tcp table h = ok (.Err ()) := by
  unfold sockets.listener.TcpSockets.listener_options at run
  cases first : listener.first with
  | none =>
    rw [first] at run
    cases Library.ok_inj run
    exact .inl ⟨rfl, nofun⟩
  | some h =>
    rw [first] at run
    obtain ⟨found, at_, run⟩ := Library.bind_ok_inv run
    cases found <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Library.result_residual_same] at run <;>
      cases Library.ok_inj run
    · exact .inl ⟨rfl, fun _ is => Option.some.inj is ▸ ⟨_, at_⟩⟩
    · exact .inr ⟨rfl, h, rfl, at_⟩

variable (tcp table)

/-- Along the list from `here`, `left` sockets at most, for one that can take a client or is taking one; `first` is the
first socket of the listener. -/
inductive ListenerStatusRun (first : sockets.TcpHandle) :
    Option sockets.TcpHandle → Usize → core.result.Result (Option sockets.tcp.TcpStatus) sockets.InvalidHandle →
      Prop where
  | first {here : Option sockets.TcpHandle} {left : Usize} {status : sockets.tcp.TcpStatus}
      (over : left = 0#usize ∨ here = none)
      (run : sockets.tcp.TcpSockets.status tcp table first = ok (.Ok status)) :
      ListenerStatusRun first here left (.Ok (some status))
  | firstStale {here : Option sockets.TcpHandle} {left : Usize} (over : left = 0#usize ∨ here = none)
      (run : sockets.tcp.TcpSockets.status tcp table first = ok (.Err ())) : ListenerStatusRun first here left (.Err ())
  | stale {h : sockets.TcpHandle} {left : Usize} (some_ : 0 < left.val)
      (row : sockets.tcp.TcpSockets.row_of tcp table h = ok (.Err ())) : ListenerStatusRun first (some h) left (.Err ())
  | takes {h : sockets.TcpHandle} {left : Usize} {status : sockets.tcp.TcpStatus} (some_ : 0 < left.val)
      (takes : status.state = .Listen ∨ status.state = .SynReceived)
      (run : sockets.tcp.TcpSockets.status tcp table h = ok (.Ok status)) :
      ListenerStatusRun first (some h) left (.Ok (some status))
  | passes {h : sockets.TcpHandle} {left less row : Usize} {state : sockets.tcp.State}
      {next : Option sockets.TcpHandle} {answer}
      (one : left.val = less.val + 1) (stands : StandsAt tcp table h row state)
      (other : ¬ (state = .Listen ∨ state = .SynReceived))
      (follows : sockets.tcp_calls.TcpSockets.next_of tcp table h = ok next)
      (more : ListenerStatusRun first next less answer) : ListenerStatusRun first (some h) left answer

variable {tcp table}

/-- Every run of the loop of `listener_status` is one of these. -/
theorem listener_status_run {first : sockets.TcpHandle} {here : Option sockets.TcpHandle} {left : Usize} {answer}
    (run : sockets.listener.TcpSockets.listener_status_loop tcp table first here left = ok answer) :
    ListenerStatusRun tcp table first here left answer := by
  unfold sockets.listener.TcpSockets.listener_status_loop at run
  by_cases over : left = 0#usize ∨ here = none
  · obtain ⟨shown, read, run⟩ : ∃ shown, sockets.tcp.TcpSockets.status tcp table first = ok shown ∧
        ok (match shown with | .Ok status => .Ok (some status) | .Err e => .Err e) = ok answer := by
      rcases over with rfl | rfl <;> simp only [gt_iff_lt, lt_self_iff_false, ite_false, ite_self] at run <;>
        obtain ⟨shown, read, run⟩ := Library.bind_ok_inv run <;> cases shown <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Library.result_residual_same] at run <;>
        exact ⟨_, read, run⟩
    cases shown <;> cases Library.ok_inj run
    · exact .first over read
    · exact .firstStale over read
  · obtain ⟨some_, more⟩ := not_or.mp over
    obtain ⟨h, rfl⟩ := Option.ne_none_iff_exists'.mp more
    have some_ : 0 < left.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
    rw [ite_eq_left (by simpa using some_)] at run
    obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
    cases found <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Library.result_residual_same] at run
    case Err => cases Library.ok_inj run; exact .stale some_ row
    case Ok at_ =>
      obtain ⟨state, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨takes, is, run⟩ := Library.bind_ok_inv run
      have same : takes = true ↔ state = .Listen ∨ state = .SynReceived := by
        cases state <;> cases Library.ok_inj is <;> simp
      split at run
      · next takes =>
        obtain ⟨shown, told, run⟩ := Library.bind_ok_inv run
        cases shown <;> simp only [Std.bind_ok, Library.result_residual_same] at run
        case Err => cases Library.ok_inj ((tcpSockets_status_err_spec told).symm.trans row)
        case Ok status =>
          cases Library.ok_inj run
          obtain rfl := Library.ok_inj (read.symm.trans (tcp_status_state row told))
          exact .takes some_ (same.mp takes) told
      · next other =>
        obtain ⟨next, follows, run⟩ := Library.bind_ok_inv run
        obtain ⟨less, one, run⟩ := Library.bind_ok_inv run
        have one : left.val = less.val + 1 := by
          have fewer := UScalar.sub_equiv left 1#usize
          rw [one] at fewer
          exact fewer.2.1
        exact .passes one ⟨row, read⟩ (mt same.mpr other) follows (listener_status_run run)
termination_by left.val

end StackGlue.Poll
