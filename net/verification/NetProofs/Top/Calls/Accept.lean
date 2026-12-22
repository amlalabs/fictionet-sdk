import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollPublicNetAcceptCases
import StackProofs.Top.Glue.PollPublicReachedSettingsHandles

/-! # `Net::accept` is the stack's `accept` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- Net's error for a listener the stack refused. -/
def acceptError : sockets.listener.AcceptError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState
  | .Unaddressable => .Unaddressable
  | .InvalidOption => .InvalidOption

/-- What the user reads of the stack's answer: a stream is the stack's handle. -/
def acceptAnswer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError →
    core.result.Result (Option fictionet_net.net.handles.TcpStream) fictionet_net.net.error.Error
  | .Ok none => .Ok none
  | .Ok (some h) => .Ok (some { h := h })
  | .Err e => .Err (acceptError e)

/-- `Net::accept` runs the stack's `accept` on the listener and nothing else. -/
theorem accept_eq {p : PublicProfile} (n : NetOf p) (listener : fictionet_net.net.handles.TcpListener) :
    fictionet_net.net.Net.accept p.tcp p.udp n listener = (do
      let r ← sockets.listener.SocketSet.accept p.tcp p.udp n.sockets listener.listening
      ok (acceptAnswer r.1, { n with sockets := r.2.1 }, { listening := r.2.2 })) := by
  simp only [fictionet_net.net.Net.accept]
  congr 1
  funext ⟨a, ss, kept⟩
  cases a with
  | Ok taken =>
    cases taken <;> simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map, acceptAnswer,
      fictionet_net.net.Net.accept.closure.Insts.CoreOpsFunctionFnOnceTupleTcpHandleTcpStream.call_once]
  | Err e =>
    cases e <;> simp [core.result.Result.Insts.CoreOpsTry.branch, acceptAnswer, acceptError,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      fictionet_net.net.error.Error.Insts.CoreConvertFromAcceptError.from]

/-- So it is one public `accept`, whose answer the user gets, and the listener is
the one the stack left. -/
theorem accept {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {listener kept : fictionet_net.net.handles.TcpListener}
    {answer} (minted : ∀ h, listener.listening.row = some h → h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.accept p.tcp p.udp n listener = ok (answer, n', kept)) :
    ∃ given next below, answer = acceptAnswer given ∧
      Leaves (before := stateOf n dev) (one (.accept listener.listening minted given next kept.listening below))
        (stateOf n' dev) := by
  rw [accept_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  exact ⟨r.1, r.2.1, run, rfl, rfl⟩

/-- A stream `Net::accept` gives names the row the listener held, so its tag is
not 0. -/
theorem accept_stream {p : PublicProfile} {n n' : NetOf p} {listener kept : fictionet_net.net.handles.TcpListener}
    {stream : fictionet_net.net.handles.TcpStream} (minted : ∀ h, listener.listening.row = some h → h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.accept p.tcp p.udp n listener = ok (.Ok (some stream), n', kept)) :
    listener.listening.row = some stream.h ∧ stream.h.tag ≠ 0#u64 := by
  rw [accept_eq] at ran
  obtain ⟨⟨given, _, _⟩, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨given_eq, -, -⟩ := rest
  cases accept_run run with
  | handover row => cases given_eq; exact ⟨row, minted _ row⟩
  | _ => cases given_eq

/-- The row the stack puts a listener on has a tag other than 0. -/
private theorem fresh_tagged {p : PublicProfile} {before after : p.Sockets} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions} {given}
    (arm : ListenFreshRun p.tcp p.udp before endpoint options given after) {h : sockets.TcpHandle}
    (row : freshRow given = some h) : h.tag ≠ 0#u64 := by
  cases arm with
  | listening add => cases row; exact add_tcp_handle_tagged add
  | full | listenRefused | optionsRefused => cases row

/-- The listener `Net::accept` leaves keeps its endpoint and its options, and the
row it holds, if any, has a tag other than 0: it can be given to the next call. -/
theorem accept_listener {p : PublicProfile} {n n' : NetOf p} {listener kept : fictionet_net.net.handles.TcpListener}
    {answer} (minted : ∀ h, listener.listening.row = some h → h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.accept p.tcp p.udp n listener = ok (answer, n', kept)) :
    kept.listening.local = listener.listening.local ∧ kept.listening.options = listener.listening.options ∧
      ∀ h, kept.listening.row = some h → h.tag ≠ 0#u64 := by
  rw [accept_eq] at ran
  obtain ⟨⟨given, _, _⟩, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨-, -, rfl⟩ := rest
  obtain ⟨sameLocal, sameOptions⟩ := accept_keeps_config run
  refine ⟨sameLocal, sameOptions, fun h row => ?_⟩
  cases accept_run run with
  | unarmed _ arm => exact fresh_tagged arm row
  | handover _ _ _ _ arm => exact fresh_tagged arm row
  | unarmedRefused | stale | pending | relisten | relistenRefused => exact minted h row

end NetCalls
