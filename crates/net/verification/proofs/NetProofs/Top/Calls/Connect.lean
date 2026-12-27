import NetProofs.Lemmas.Calls.Endpoints
import NetProofs.Lemmas.Calls.SettingsError
import StackProofs.Effect.AddTcp
import StackProofs.Effect.InterfaceContext
import StackProofs.Effect.SocketSetMut

/-! # The stack calls of `net.connect_with(remote, local, options)` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- Net's error for a connect the stack refused. -/
def connectError : sockets.tcp.ConnectError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState
  | .Unaddressable => .Unaddressable

private theorem connectError_eq (e : sockets.tcp.ConnectError) :
    core.convert.IntoFrom.into fictionet_net.net.error.Error.Insts.CoreConvertFromConnectError e =
      ok (connectError e) := by
  cases e <;> rfl

/-- `net.connect_with(remote, local, options)` is these calls, whether or not they return. -/
theorem connect_with_eq {p : PublicProfile} {T S : Type} (intoRemote : core.convert.Into T fictionet_net.wire.IpEndpoint)
    (into : core.convert.Into S fictionet_net.wire.IpListenEndpoint) (n : NetOf p) (remote : T) («local» : S)
    (options : sockets.tcp.TcpOptions) :
    fictionet_net.net.Net.connect_with p.tcp p.udp intoRemote into n remote «local» options = (do
      let to_ ← intoRemote.into remote
      let named ← into.into «local»
      let r ← sockets.SocketSet.add_tcp p.tcp p.udp n.sockets
      match r.1 with
      | .Err _ => ok (.Err .Full, { n with sockets := r.2 })
      | .Ok h => do
        let made : NetOf p := { n with sockets := r.2 }
        let set ← sockets.tcp.TcpSockets.set_options p.tcp made.sockets.tcp h options
        match set.1 with
        | .Err e => do
          let left ← sockets.SocketSet.remove_tcp p.tcp p.udp { made.sockets with tcp := set.2 } h
          ok (.Err (tcpSettingsError e), { made with sockets := left.2 })
        | .Ok _ => do
          let opened ← sockets.tcp_calls.TcpSockets.connect p.tcp set.2 h made.iface.core.cx made.iface.core.stack (stackEndpoint to_)
            (stackListenEndpoint named)
          match opened.1 with
          | .Err e => do
            let left ← sockets.SocketSet.remove_tcp p.tcp p.udp { made.sockets with tcp := opened.2.1 } h
            ok (.Err (connectError e), { iface := { core := { made.iface.core with cx := opened.2.2 } }, sockets := left.2 })
          | .Ok _ => ok (.Ok { h }, { iface := { core := { made.iface.core with cx := opened.2.2 } }, sockets := { made.sockets with tcp := opened.2.1 } })) := by
  unfold fictionet_net.net.Net.connect_with
  congr 1
  funext to_
  simp only [endpoint_into_eq, Std.bind_ok]
  congr 1
  funext named
  simp only [listen_endpoint_into_eq, Std.bind_ok]
  congr 1
  funext ⟨r, made⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, error_from_full_eq]
  | Ok h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry_apply_pair, Std.bind_ok]
    simp only [socket_set_tcp_mut_eq, Std.uncurry_apply_pair, Std.bind_ok]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e =>
      simp only [tcpSettingsError_eq, Std.bind_ok]
      congr 1
    | Ok u =>
      simp only [fictionet_net.iface.InterfaceOf.context_and_stack, interface_context_and_stack_eq, Std.uncurry_apply_pair, Std.bind_ok]
      congr 1
      funext ⟨opened, last, context⟩
      cases opened with
      | Err e =>
        simp only [connectError_eq, Std.bind_ok]
        congr 1
      | Ok u => rfl

/-- The stack calls of `net.connect_with(remote, local, options)`, in order, and the user's answer: one case for
each path the code takes. `to_` and `named` are the endpoints the user named. `h` is the row
`addTcp` gave, and its tag is not 0 (`minted`). A refused row is given to `removeTcp`, whose answer
(`removed`) the code does not read. -/
inductive ConnectCalls {p : PublicProfile} (to_ : fictionet_net.wire.IpEndpoint)
    (named : fictionet_net.wire.IpListenEndpoint) (options : sockets.tcp.TcpOptions)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      core.result.Result fictionet_net.net.handles.TcpStream fictionet_net.net.error.Error → Prop
  /-- No row is free. -/
  | full (next : p.Sockets) (added) :
      ConnectCalls to_ named options before
        (one (.addTcp (.Err ()) next added))
        (.Err .Full)
  /-- The options are refused; `removeTcp` is called. -/
  | refusedOptions (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (e : sockets.tcp.OptionsError) (kept : p.TcpTable) (changed)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      ConnectCalls to_ named options before
        (.cons (.addTcp (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Err e) kept changed)
            (one (.removeTcp h minted removed last remove))))
        (.Err (tcpSettingsError e))
  /-- The connect is refused; `removeTcp` is called. -/
  | refused (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed)
      (e : sockets.tcp.ConnectError) (tried : p.TcpTable) (context : iface.context.Context) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      ConnectCalls to_ named options before
        (.cons (.addTcp (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (.cons (.connect h minted (stackEndpoint to_) (stackListenEndpoint named) (.Err e) tried context asked)
              (one (.removeTcp h minted removed last remove)))))
        (.Err (connectError e))
  /-- Taken: the user holds the added row, connecting. -/
  | taken (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed) (last : p.TcpTable) (context : iface.context.Context) (asked) :
      ConnectCalls to_ named options before
        (.cons (.addTcp (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (one (.connect h minted (stackEndpoint to_) (stackListenEndpoint named) (.Ok ()) last context asked))))
        (.Ok { h })

/-- The endpoints are read by `intoRemote` and `into` first. Then, whatever
`net.connect_with(remote, local, options)` answered, it made the stack calls of one of the cases and
nothing else, and they leave the network it left. -/
theorem connect_with {p : PublicProfile} {T S : Type} {intoRemote : core.convert.Into T fictionet_net.wire.IpEndpoint}
    {into : core.convert.Into S fictionet_net.wire.IpListenEndpoint} {remote : T} {«local» : S}
    {n n' : NetOf p} {dev : p.D} {options : sockets.tcp.TcpOptions}
    {answer : core.result.Result fictionet_net.net.handles.TcpStream fictionet_net.net.error.Error}
    (ran : fictionet_net.net.Net.connect_with p.tcp p.udp intoRemote into n remote «local» options = ok (answer, n')) :
    ∃ to_ named, intoRemote.into remote = ok to_ ∧ into.into «local» = ok named ∧
      ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev),
        ConnectCalls to_ named options (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.connect_with at ran
  obtain ⟨to_, convertedRemote, ran⟩ := Counted.bind_ok_inv ran
  simp only [endpoint_into_eq, Std.bind_ok] at ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  simp only [listen_endpoint_into_eq, Std.bind_ok] at ran
  refine ⟨to_, named, convertedRemote, converted, ?_⟩
  obtain ⟨⟨r, next⟩, added, ran⟩ := Counted.bind_ok_inv ran
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, error_from_full_eq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨_, .full next added⟩
  | Ok h =>
    obtain ⟨_, _, _, _, row⟩ := add_tcp_taken p.storage.tcpEntries added
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry, Std.bind_ok] at ran
    simp only [socket_set_tcp_mut_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      simp only [tcpSettingsError_eq, Std.bind_ok] at ran
      obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
      simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨_, .refusedOptions h row.tag next added e kept changed removed last remove⟩
    | Ok u =>
      simp only [fictionet_net.iface.InterfaceOf.context_and_stack, interface_context_and_stack_eq, Std.uncurry, Std.bind_ok] at ran
      obtain ⟨⟨r, tried, context⟩, asked, ran⟩ := Counted.bind_ok_inv ran
      cases r with
      | Err e =>
        simp only [connectError_eq, Std.bind_ok] at ran
        obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
        simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        have done := ConnectCalls.refused (to_ := to_) (named := named) (before := stateOf n dev) h row.tag
          next added kept changed e tried context asked removed last remove
        exact ⟨_, done⟩
      | Ok u =>
        simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        have done := ConnectCalls.taken (to_ := to_) (named := named) (before := stateOf n dev) h row.tag
          next added kept changed tried context asked
        exact ⟨_, done⟩

end NetCalls
