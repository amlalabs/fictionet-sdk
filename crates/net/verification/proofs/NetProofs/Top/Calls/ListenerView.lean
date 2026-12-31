import NetProofs.Acceptance.SocketCalls
import StackProofs.Effect.SocketViewCalls

/-! # What a view of a listener does

The view reaches the listener and the table through references of any kind: `named` and `lent` say what they lend. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

section

variable {p : PublicProfile} {L T : Type} (handle : core.ops.deref.Deref L TcpListener)
  (read : core.ops.deref.Deref T p.TcpTable) {view : fictionet_net.net.view.Listener L T} {listener : TcpListener}
  {table : p.TcpTable}

/-- `Listener::status` is the stack's `listener_status`. -/
theorem listener_view_status_eq (named : handle.deref view.handle = ok listener) (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Listener.status p.tcp handle read view =
      sockets.listener.TcpSockets.listener_status p.tcp table listener.listening := by
  simp only [fictionet_net.net.view.Listener.status, named, lent, Std.bind_ok]

/-- `Listener::is_listening` reads the state of that status. -/
theorem listener_view_is_listening_eq (named : handle.deref view.handle = ok listener)
    (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Listener.is_listening p.tcp handle read view =
      showing (sockets.listener.TcpSockets.listener_status p.tcp table listener.listening)
        (told fun status => status.any (takes ·.state)) := by
  simp only [fictionet_net.net.view.Listener.is_listening, listener_view_status_eq handle read named lent, showing]
  congr 1
  funext given
  cases given with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, told,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok status =>
    cases status with
    | none => simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some_and, told]
    | some status =>
      simp only [told, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some_and, Std.bind_ok,
        fictionet_net.net.view.Listener.is_listening.closure.Insts.CoreOpsFunctionFnOnceTupleTcpStatusBool.call_once,
        Option.any_some]
      cases status.state <;> simp only [Std.bind_ok, takes]

/-- `Listener::options` is the stack's `listener_options`. -/
theorem listener_view_options_eq (named : handle.deref view.handle = ok listener)
    (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Listener.options p.tcp handle read view =
      sockets.listener.TcpSockets.listener_options p.tcp table listener.listening := by
  simp only [fictionet_net.net.view.Listener.options, named, lent, Std.bind_ok]

end

/-- The call through `&mut` of the table is the table's own. -/
theorem tcp_view_set_listener_options {p : PublicProfile} :
    sockets.calls.TcpCallsMutATcpSockets.set_listener_options p.tcp = sockets.listener.TcpSockets.set_listener_options p.tcp := by
  funext _ _ _
  exact bind_pure (m := Result) _

/-- `Listener::set_options`, through `&mut` of the listener and the table, is the stack's `set_listener_options`. -/
theorem listener_view_set_options_eq {p : PublicProfile} (listener : TcpListener) (table : p.TcpTable)
    (options : sockets.tcp.TcpOptions) :
    fictionet_net.net.view.ListenerLTcpCalls.set_options p.tcp (mutRef _) (mutRef _) { handle := listener, table } options =
      (do
        let (answer, table, listening) ←
          sockets.listener.TcpSockets.set_listener_options p.tcp table listener.listening options
        ok (answer, { handle := { listening }, table })) := by
  simp only [fictionet_net.net.view.ListenerLTcpCalls.set_options, StackEffect.tcp_view_by_ref,
    tcp_view_set_listener_options, mutRef, Std.bind_ok]
  rfl

end NetAccept
