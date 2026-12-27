import NetProofs.Lemmas.Calls.Endpoints
import NetProofs.Lemmas.Calls.NewTcp
import NetProofs.Lemmas.Calls.SettingsError
import StackProofs.Effect.SocketSetMut

/-! # The stack calls of `net.listen(local)` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- Net's error for a listen the stack refused. -/
def listenError : sockets.tcp.ListenError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState
  | .Unaddressable => .Unaddressable

private theorem listenError_eq (e : sockets.tcp.ListenError) :
    core.convert.IntoFrom.into fictionet_net.net.error.Error.Insts.CoreConvertFromListenError e =
      ok (listenError e) := by
  cases e <;> rfl

/-- `net.listen(local)` is these calls, whether or not they return. -/
theorem listen_eq {p : PublicProfile} {T : Type} (into : core.convert.Into T fictionet_net.wire.IpListenEndpoint)
    (n : NetOf p) («local» : T) :
    fictionet_net.net.Net.listen p.tcp p.udp into n «local» = (do
      let named ← into.into «local»
      let r ← fictionet_net.net.Net.new_tcp p.tcp p.udp n
      match r.1 with
      | .Err e => ok (.Err e, r.2)
      | .Ok (h, options) => do
        let made := r.2
        let set ← sockets.tcp.TcpSockets.set_options p.tcp made.sockets.tcp h options
        match set.1 with
        | .Err e => do
          let left ← sockets.SocketSet.remove_tcp p.tcp p.udp { made.sockets with tcp := set.2 } h
          ok (.Err (tcpSettingsError e), { made with sockets := left.2 })
        | .Ok _ => do
          let opened ← sockets.tcp_calls.TcpSockets.listen p.tcp set.2 h (stackListenEndpoint named)
          match opened.1 with
          | .Err e => do
            let left ← sockets.SocketSet.remove_tcp p.tcp p.udp { made.sockets with tcp := opened.2 } h
            ok (.Err (listenError e), { made with sockets := left.2 })
          | .Ok _ => ok (.Ok { listening := { row := some h, «local» := stackListenEndpoint named, options } }, { made with sockets := { made.sockets with tcp := opened.2 } })) := by
  unfold fictionet_net.net.Net.listen
  congr 1
  funext named
  simp only [listen_endpoint_into_eq, Std.bind_ok]
  congr 1
  funext ⟨r, made⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok new =>
    obtain ⟨h, options⟩ := new
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair, Std.bind_ok]
    unfold fictionet_net.net.Net.listen_row
    simp only [socket_set_tcp_mut_eq, Std.uncurry_apply_pair, Std.bind_ok]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e =>
      simp only [tcpSettingsError_eq, Std.bind_ok]
      congr 1
    | Ok u =>
      simp only [Std.uncurry_apply_pair]
      congr 1
      funext ⟨opened, last⟩
      cases opened with
      | Err e =>
        simp only [listenError_eq, Std.bind_ok]
        congr 1
      | Ok u => rfl

/-- The stack calls of `net.listen(local)`, in order, and the user's answer: one case for each
path the code takes. `named` is the endpoint the user named. `h` is the row `addTcp` gave, and its
tag is not 0 (`minted`). A refused row is given to `removeTcp`, whose answer (`removed`) the code
does not read. -/
inductive ListenCalls {p : PublicProfile} (named : fictionet_net.wire.IpListenEndpoint)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      core.result.Result fictionet_net.net.handles.TcpListener fictionet_net.net.error.Error → Prop
  /-- No row is free. -/
  | full (next : p.Sockets) (added) :
      ListenCalls named before
        (one (.addTcp (.Err ()) next added))
        (.Err .Full)
  /-- The listen is refused; `removeTcp` is called. -/
  | refused (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (options : sockets.tcp.TcpOptions) (read)
      (kept : p.TcpTable) (changed)
      (e : sockets.tcp.ListenError) (tried : p.TcpTable) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      ListenCalls named before
        (.cons (.addTcp (.Ok h) next added)
          (.cons (.tcpOptions h minted (.Ok options) read)
            (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
              (.cons (.listen h minted (stackListenEndpoint named) (.Err e) tried asked)
                (one (.removeTcp h minted removed last remove))))))
        (.Err (listenError e))
  /-- Taken: the user holds the added row, listening on the endpoint named, with its options. -/
  | taken (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (options : sockets.tcp.TcpOptions) (read)
      (kept : p.TcpTable) (changed) (last : p.TcpTable) (asked) :
      ListenCalls named before
        (.cons (.addTcp (.Ok h) next added)
          (.cons (.tcpOptions h minted (.Ok options) read)
            (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
              (one (.listen h minted (stackListenEndpoint named) (.Ok ()) last asked)))))
        (.Ok { listening := { row := some h, «local» := stackListenEndpoint named, options } })

/-- The endpoint is read by `into` first. Then, whatever `net.listen(local)` answered, it made the
stack calls of one of the cases and nothing else, and they leave the network it left. -/
theorem listen {p : PublicProfile} {T : Type} {into : core.convert.Into T fictionet_net.wire.IpListenEndpoint}
    {«local» : T} {n n' : NetOf p} {dev : p.D}
    {answer : core.result.Result fictionet_net.net.handles.TcpListener fictionet_net.net.error.Error}
    (ran : fictionet_net.net.Net.listen p.tcp p.udp into n «local» = ok (answer, n')) :
    ∃ named, into.into «local» = ok named ∧
      ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev), ListenCalls named (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.listen at ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  simp only [listen_endpoint_into_eq, Std.bind_ok] at ran
  refine ⟨named, converted, ?_⟩
  obtain ⟨⟨first, made⟩, new, ran⟩ := Counted.bind_ok_inv ran
  cases new_tcp new with
  | full next added =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨_, .full next added⟩
  | added h next options added read =>
    obtain ⟨_, _, _, _, row⟩ := add_tcp_taken p.storage.tcpEntries added
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry, Std.bind_ok] at ran
    unfold fictionet_net.net.Net.listen_row at ran
    simp only [socket_set_tcp_mut_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    cases new_tcp_options_taken added read changed
    obtain ⟨⟨r, tried⟩, asked, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      simp only [listenError_eq, Std.bind_ok] at ran
      obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
      simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨_, .refused h row.tag next added options read kept changed e tried asked removed last remove⟩
    | Ok u =>
      simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨_, .taken h row.tag next added options read kept changed tried asked⟩

end NetCalls
