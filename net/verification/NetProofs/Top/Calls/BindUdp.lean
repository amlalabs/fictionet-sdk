import NetProofs.Lemmas.Calls.Endpoints
import NetProofs.Lemmas.Calls.NewUdp
import NetProofs.Lemmas.Calls.SettingsError
import StackProofs.Effect.SocketSetMut

/-! # The stack calls of `net.bind_udp(local)` -/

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

/-- `net.bind_udp(local)` is these calls, whether or not they return. -/
theorem bind_udp_eq {p : PublicProfile} {T : Type} (into : core.convert.Into T fictionet_net.wire.IpListenEndpoint)
    (n : NetOf p) («local» : T) :
    fictionet_net.net.Net.bind_udp p.tcp p.udp into n «local» = (do
      let named ← into.into «local»
      let r ← fictionet_net.net.Net.new_udp p.tcp p.udp n
      match r.1 with
      | .Err e => ok (.Err e, r.2)
      | .Ok (h, options) => do
        let made := r.2
        let set ← sockets.udp_calls.UdpSockets.set_options p.udp made.sockets.udp h options
        match set.1 with
        | .Err e => do
          let left ← sockets.SocketSet.remove_udp p.tcp p.udp { made.sockets with udp := set.2 } h
          ok (.Err (udpSettingsError e), { made with sockets := left.2 })
        | .Ok _ => do
          let opened ← sockets.udp_calls.UdpSockets.bind p.udp set.2 h (stackListenEndpoint named)
          match opened.1 with
          | .Err e => do
            let left ← sockets.SocketSet.remove_udp p.tcp p.udp { made.sockets with udp := opened.2 } h
            ok (.Err (bindError e), { made with sockets := left.2 })
          | .Ok _ => ok (.Ok { h }, { made with sockets := { made.sockets with udp := opened.2 } })) := by
  unfold fictionet_net.net.Net.bind_udp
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
    unfold fictionet_net.net.Net.bind_row
    simp only [socket_set_udp_mut_eq, Std.uncurry_apply_pair, Std.bind_ok]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e =>
      simp only [udpSettingsError_eq, Std.bind_ok]
      congr 1
    | Ok u =>
      simp only [Std.uncurry_apply_pair]
      congr 1
      funext ⟨opened, last⟩
      cases opened with
      | Err e =>
        simp only [bindError_eq, Std.bind_ok]
        congr 1
      | Ok u => rfl

/-- The stack calls of `net.bind_udp(local)`, in order, and the user's answer: one case for each
path the code takes. `named` is the endpoint the user named. `h` is the row `addUdp` gave, and its
tag is not 0 (`minted`). A refused row is given to `removeUdp`, whose answer (`removed`) the code
does not read. -/
inductive BindUdpCalls {p : PublicProfile} (named : fictionet_net.wire.IpListenEndpoint)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      core.result.Result fictionet_net.net.handles.UdpSocket fictionet_net.net.error.Error → Prop
  /-- No row is free. -/
  | full (synced : p.Sockets) (sync) (next : p.Sockets) (added) :
      BindUdpCalls named before
        (.cons (.syncSockets synced sync) (one (.addUdp (.Err ()) next added)))
        (.Err .Full)
  /-- The bind is refused; `removeUdp` is called. -/
  | refused (synced : p.Sockets) (sync)
      (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (options : sockets.udp.UdpOptions) (read)
      (kept : p.UdpTable) (changed)
      (e : sockets.udp.BindError) (tried : p.UdpTable) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      BindUdpCalls named before
        (.cons (.syncSockets synced sync) (.cons (.addUdp (.Ok h) next added)
          (.cons (.udpOptions h minted (.Ok options) read)
            (.cons (.setUdpOptions h minted options (.Ok ()) kept changed)
              (.cons (.bindUdp h minted (stackListenEndpoint named) (.Err e) tried asked)
                (one (.removeUdp h minted removed last remove)))))))
        (.Err (bindError e))
  /-- Taken: the user holds the added row, bound to the endpoint named. -/
  | taken (synced : p.Sockets) (sync)
      (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (options : sockets.udp.UdpOptions) (read)
      (kept : p.UdpTable) (changed) (last : p.UdpTable) (asked) :
      BindUdpCalls named before
        (.cons (.syncSockets synced sync) (.cons (.addUdp (.Ok h) next added)
          (.cons (.udpOptions h minted (.Ok options) read)
            (.cons (.setUdpOptions h minted options (.Ok ()) kept changed)
              (one (.bindUdp h minted (stackListenEndpoint named) (.Ok ()) last asked))))))
        (.Ok { h })

/-- The endpoint is read by `into` first. Then, whatever `net.bind_udp(local)` answered, it made the
stack calls of one of the cases and nothing else, and they leave the network it left. -/
theorem bind_udp {p : PublicProfile} {T : Type} {into : core.convert.Into T fictionet_net.wire.IpListenEndpoint}
    {«local» : T} {n n' : NetOf p} {dev : p.D}
    {answer : core.result.Result fictionet_net.net.handles.UdpSocket fictionet_net.net.error.Error}
    (ran : fictionet_net.net.Net.bind_udp p.tcp p.udp into n «local» = ok (answer, n')) :
    ∃ named, into.into «local» = ok named ∧
      ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev), BindUdpCalls named (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.bind_udp at ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  simp only [listen_endpoint_into_eq, Std.bind_ok] at ran
  refine ⟨named, converted, ?_⟩
  obtain ⟨⟨first, made⟩, new, ran⟩ := Counted.bind_ok_inv ran
  cases new_udp new with
  | full synced next sync added =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨_, .full synced sync next added⟩
  | added h synced next options sync added read =>
    obtain ⟨_, _, row⟩ := add_udp_new p.storage.udpEntries added
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.uncurry, Std.bind_ok] at ran
    unfold fictionet_net.net.Net.bind_row at ran
    simp only [socket_set_udp_mut_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    cases new_udp_options_taken added read changed
    obtain ⟨⟨r, tried⟩, asked, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      simp only [bindError_eq, Std.bind_ok] at ran
      obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
      simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨_, .refused synced sync h row.tag next added options read kept changed e tried asked removed last remove⟩
    | Ok u =>
      simp only [Std.uncurry, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨_, .taken synced sync h row.tag next added options read kept changed tried asked⟩

end NetCalls
