import NetProofs.Lemmas.Calls.Refused
import StackProofs.Effect.SocketViewCalls

/-! # What a view of a listener does

A listener keeps the options its connections start with, and may hold a row. The view reaches the listener
and the table through references of any kind: `named` and `lent` say what they lend. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

section

variable {p : PublicProfile} {L T : Type} (handle : core.ops.deref.Deref L TcpListener)
  (read : core.ops.deref.Deref T p.TcpTable) {view : fictionet_net.net.view.Listener L T} {listener : TcpListener}
  {table : p.TcpTable} {h : sockets.TcpHandle}

/-- `Listener::status` is the stack's `status` of the row, if there is one. -/
theorem listener_view_status_eq (named : handle.deref view.handle = ok listener) (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Listener.status p.tcp handle read view = match listener.listening.row with
      | none => ok (.Ok none)
      | some h => showing (sockets.tcp.TcpSockets.status p.tcp table h) (told dead some) := by
  simp only [fictionet_net.net.view.Listener.status, named, Std.bind_ok]
  cases listener.listening.row with
  | none => rfl
  | some h =>
    simp only [lent, Std.bind_ok, showing]
    congr 1
    funext given
    cases given <;> simp [core.result.Result.Insts.CoreOpsTry.branch, told, from_dead_eq,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `Listener::is_listening` reads the state of that status. -/
theorem listener_view_is_listening_eq (named : handle.deref view.handle = ok listener)
    (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Listener.is_listening p.tcp handle read view = match listener.listening.row with
      | none => ok (.Ok false)
      | some h => showing (sockets.tcp.TcpSockets.status p.tcp table h) (told dead (takes ·.state)) := by
  simp only [fictionet_net.net.view.Listener.is_listening, listener_view_status_eq handle read named lent]
  cases listener.listening.row with
  | none => simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some_and]
  | some h =>
    simp only [showing, Std.bind_assoc, Std.bind_ok]
    congr 1
    funext given
    cases given with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, told,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok status =>
      simp only [told, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some_and, Std.bind_ok,
        fictionet_net.net.view.Listener.is_listening.closure.Insts.CoreOpsFunctionFnOnceTupleTcpStatusBool.call_once]
      cases status.state <;> simp only [Std.bind_ok, takes]

/-- `Listener::options` asks the stack for the row's options, if there is a row, and gives the ones the
listener keeps. -/
theorem listener_view_options_eq (named : handle.deref view.handle = ok listener)
    (lent : read.deref view.table = ok table) :
    fictionet_net.net.view.Listener.options p.tcp handle read view = match listener.listening.row with
      | none => ok (.Ok listener.listening.options)
      | some h => showing (sockets.tcp.TcpSockets.options p.tcp table h) (told dead fun _ => listener.listening.options) := by
  simp only [fictionet_net.net.view.Listener.options, named, Std.bind_ok]
  cases listener.listening.row with
  | none => rfl
  | some h =>
    simp only [lent, Std.bind_ok, showing]
    congr 1
    funext given
    cases given <;> simp [core.result.Result.Insts.CoreOpsTry.branch, told, from_dead_eq,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end

/-- `Listener::set_options`, through `&mut` of the listener and the table. With no row it checks the hop
limit itself; with one the stack's `set_options` does. -/
theorem listener_view_set_options_eq {p : PublicProfile} (listener : TcpListener) (table : p.TcpTable)
    (options : sockets.tcp.TcpOptions) :
    fictionet_net.net.view.ListenerLTcpCalls.set_options p.tcp (mutRef _) (mutRef _) { handle := listener, table } options =
      match listener.listening.row with
      | none => if NoHops options then ok (.Err .InvalidOption, { handle := listener, table })
          else ok (.Ok (), { handle := { listening := { listener.listening with options } }, table })
      | some h => (do
        let r ← sockets.tcp.TcpSockets.set_options p.tcp table h options
        ok (told tcpOptionRefused id r.1, {
          handle := match r.1 with
            | .Ok _ => { listening := { listener.listening with options } }
            | .Err _ => listener
          table := r.2 })) := by
  simp only [fictionet_net.net.view.ListenerLTcpCalls.set_options,
    StackEffect.tcp_view_by_ref, StackEffect.tcp_view_set_options, sockets.tcp.TcpOptions.get_hop_limit,
    mutRef, sharedRef, Std.bind_ok]
  cases row : listener.listening.row with
  | none =>
    rcases options with ⟨_, _, _, _, _ | i, _, _, _⟩
    · simp [NoHops, row]
    · dsimp only
      split
      · simp [NoHops]
      · next other =>
        have some_hops : i ≠ 0#u8 := other
        simp [NoHops, some_hops, row]
  | some h =>
    simp only [Std.uncurry, id]
    congr 1
    funext ⟨given, _⟩
    cases given <;> simp [core.result.Result.Insts.CoreOpsTry.branch, told, from_tcp_options_error_eq, row,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end NetAccept
