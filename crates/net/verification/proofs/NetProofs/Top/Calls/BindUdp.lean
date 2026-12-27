import NetProofs.Lemmas.Calls.Endpoints
import NetProofs.Lemmas.Calls.InterfaceCore
import NetProofs.Lemmas.Calls.SettingsError
import StackProofs.Effect.AddUdp
import StackProofs.Effect.SocketSetMut

/-! # The stack calls of `net.bind_udp_with(local, options)` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- Net's error for a bind the stack refused. -/
def bindError : sockets.udp.BindError → fictionet_net.net.error.Error
  | .InvalidHandle => .InvalidHandle
  | .InvalidState => .InvalidState
  | .Unaddressable => .Unaddressable
  | .InUse => .InUse
  | .NotLocal => .NotLocal

private theorem bindError_eq (e : sockets.udp.BindError) :
    core.convert.IntoFrom.into fictionet_net.net.error.Error.Insts.CoreConvertFromBindError e = ok (bindError e) := by
  cases e <;> rfl

/-- `net.bind_udp_with(local, options)` is these calls, whether or not they return. -/
theorem bind_udp_with_eq {p : PublicProfile} {T : Type} (into : core.convert.Into T fictionet_net.wire.IpListenEndpoint)
    (n : NetOf p) («local» : T)
    (options : sockets.udp.UdpOptions) :
    fictionet_net.net.Net.bind_udp_with p.tcp p.udp into n «local» options = (do
      let named ← into.into «local»
      let r ← sockets.SocketSet.add_udp p.tcp p.udp n.sockets
      match r.1 with
      | .Err _ => ok (.Err .Full, { n with sockets := r.2 })
      | .Ok h => do
        let made : NetOf p := { n with sockets := r.2 }
        let set ← sockets.udp_calls.UdpSockets.set_options p.udp made.sockets.udp h options
        match set.1 with
        | .Err e => do
          let left ← sockets.SocketSet.remove_udp p.tcp p.udp { made.sockets with udp := set.2 } h
          ok (.Err (udpSettingsError e), { made with sockets := left.2 })
        | .Ok _ => do
          let opened ← iface.InterfaceOf.bind_udp p.tcp p.udp made.iface.core { made.sockets with udp := set.2 } h
            (stackListenEndpoint named)
          match opened.1 with
          | .Err e => do
            let left ← sockets.SocketSet.remove_udp p.tcp p.udp opened.2 h
            ok (.Err (bindError e), { made with sockets := left.2 })
          | .Ok _ => ok (.Ok { h }, { made with sockets := opened.2 })) := by
  unfold fictionet_net.net.Net.bind_udp_with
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
    simp only [socket_set_udp_mut_eq, Std.uncurry_apply_pair, Std.bind_ok]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e =>
      simp only [udpSettingsError_eq, Std.bind_ok]
      congr 1
    | Ok u =>
      simp only [Std.uncurry_apply_pair, interface_core_eq, Std.bind_ok]
      congr 1
      funext ⟨opened, last⟩
      cases opened with
      | Err e =>
        simp only [bindError_eq, Std.bind_ok]
        congr 1
      | Ok u => rfl

/-- The stack calls of `net.bind_udp_with(local, options)`, in order, and the user's answer: one case for each
path the code takes. `named` is the endpoint the user named. `h` is the row `addUdp` gave, and its
tag is not 0 (`minted`). A refused row is given to `removeUdp`, whose answer (`removed`) the code
does not read. -/
inductive BindUdpCalls {p : PublicProfile} (named : fictionet_net.wire.IpListenEndpoint)
    (options : sockets.udp.UdpOptions)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      core.result.Result fictionet_net.net.handles.UdpSocket fictionet_net.net.error.Error → Prop
  /-- No row is free. -/
  | full (next : p.Sockets) (added) :
      BindUdpCalls named options before (one (.addUdp (.Err ()) next added)) (.Err .Full)
  /-- The options are refused; `removeUdp` is called. -/
  | refusedOptions (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (e : sockets.udp.UdpOptionsError) (kept : p.UdpTable) (changed)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      BindUdpCalls named options before
        (.cons (.addUdp (.Ok h) next added)
          (.cons (.setUdpOptions h minted options (.Err e) kept changed)
            (one (.removeUdp h minted removed last remove))))
        (.Err (udpSettingsError e))
  /-- The bind is refused; `removeUdp` is called. -/
  | refused (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.UdpTable) (changed)
      (e : sockets.udp.BindError) (tried : p.Sockets) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      BindUdpCalls named options before
        (.cons (.addUdp (.Ok h) next added)
          (.cons (.setUdpOptions h minted options (.Ok ()) kept changed)
            (.cons (.bindUdp h minted (stackListenEndpoint named) (.Err e) tried asked)
              (one (.removeUdp h minted removed last remove)))))
        (.Err (bindError e))
  /-- Taken: the user holds the added row, bound to the endpoint named. -/
  | taken (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.UdpTable) (changed) (last : p.Sockets) (asked) :
      BindUdpCalls named options before
        (.cons (.addUdp (.Ok h) next added)
          (.cons (.setUdpOptions h minted options (.Ok ()) kept changed)
            (one (.bindUdp h minted (stackListenEndpoint named) (.Ok ()) last asked))))
        (.Ok { h })

/-- The endpoint is read by `into` first. Then, whatever `net.bind_udp_with(local, options)` answered, it made the
stack calls of one of the cases and nothing else, and they leave the network it left. -/
theorem bind_udp_with {p : PublicProfile} {T : Type} {into : core.convert.Into T fictionet_net.wire.IpListenEndpoint}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {options : sockets.udp.UdpOptions}
    {answer : core.result.Result fictionet_net.net.handles.UdpSocket fictionet_net.net.error.Error}
    (ran : fictionet_net.net.Net.bind_udp_with p.tcp p.udp into n «local» options = ok (answer, n')) :
    ∃ named, into.into «local» = ok named ∧
      ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev), BindUdpCalls named options (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.bind_udp_with at ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  simp only [listen_endpoint_into_eq, Std.bind_ok] at ran
  refine ⟨named, converted, ?_⟩
  obtain ⟨⟨r, next⟩, added, ran⟩ := Counted.bind_ok_inv ran
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, error_from_full_eq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨_, .full next added⟩
  | Ok h =>
    obtain ⟨_, _, row⟩ := add_udp_new p.storage.udpEntries added
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry, Std.bind_ok] at ran
    simp only [socket_set_udp_mut_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      simp only [udpSettingsError_eq, Std.bind_ok] at ran
      obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
      simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨_, .refusedOptions h row.tag next added e kept changed removed last remove⟩
    | Ok u =>
      simp only [interface_core_eq, Std.bind_ok] at ran
      obtain ⟨⟨r, tried⟩, asked, ran⟩ := Counted.bind_ok_inv ran
      cases r with
      | Err e =>
        simp only [bindError_eq, Std.bind_ok] at ran
        obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
        simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact ⟨_, .refused h row.tag next added kept changed e tried asked removed last remove⟩
      | Ok u =>
        simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact ⟨_, .taken h row.tag next added kept changed tried asked⟩

end NetCalls
