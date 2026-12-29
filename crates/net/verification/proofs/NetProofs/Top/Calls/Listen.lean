import NetProofs.Acceptance.OpenCalls
import StackProofs.Effect.AddTcp
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.SocketViewCalls

/-! # The stack calls of `net.listen_with(local, options)` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

/-- `net.listen_with(local, options)` is these calls, whether or not they return. -/
theorem listen_with_eq (p : PublicProfile) {T : Type} (into : core.convert.Into T ListenEnd) (n : NetOf p) (at_ : T)
    (options : TcpOptions) : nativeOpens.listenWith p into n at_ options = (do
      let named ← into.into at_
      onNewTcp .Full .InvalidOption n options fun n h => do
        let (answer, tcp) ← sockets.tcp_calls.TcpSockets.listen p.tcp n.sockets.tcp h named
        ok (opened listenRefused { listening := { row := some h, «local» := named, options } } answer, withTcp n tcp)) := by
  unfold nativeOpens fictionet_net.net.Net.listen_with onNewTcp
  refine congrArg (Std.bind _) (funext fun named => ?_)
  congr 1
  funext ⟨added, next⟩
  cases added with
  | Err e => rfl
  | Ok h =>
    simp only [socket_set_tcp_mut_eq, tcp_view_set_options, tcp_view_listen, Std.uncurry_apply_pair, Std.bind_ok]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e => simp only [Std.uncurry_apply_pair, Std.bind_ok]; rfl
    | Ok u =>
      simp only [Std.bind_assoc, Std.uncurry_apply_pair]
      congr 1
      funext ⟨answer, last⟩
      cases answer <;> simp only [Std.uncurry_apply_pair, Std.bind_ok] <;> rfl

/-- The stack calls of `net.listen_with(local, options)`, in order, and the user's answer: one case for each
path the code takes. `named` is the endpoint the user named. `h` is the row `addTcp` gave, and its
tag is not 0 (`minted`). A refused row is given to `removeTcp`, whose answer (`removed`) the code
does not read. -/
inductive ListenCalls {p : PublicProfile} (named : ListenEnd)
    (options : sockets.tcp.TcpOptions)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      SocketAnswer TcpListener ListenError → Prop
  /-- No row is free. -/
  | full (next : p.Sockets) (added) :
      ListenCalls named options before
        (one (.addTcp (.Err ()) next added))
        (.Err .Full)
  /-- The options are refused; `removeTcp` is called. -/
  | refusedOptions (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (e : sockets.tcp.OptionsError) (kept : p.TcpTable) (changed)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      ListenCalls named options before
        (.cons (.addTcp (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Err e) kept changed)
            (one (.removeTcp h minted removed last remove))))
        (.Err .InvalidOption)
  /-- The listen is refused; `removeTcp` is called. -/
  | refused (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed)
      (e : sockets.tcp.ListenError) (tried : p.TcpTable) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      ListenCalls named options before
        (.cons (.addTcp (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (.cons (.listen h minted named (.Err e) tried asked)
              (one (.removeTcp h minted removed last remove)))))
        (.Err (listenRefused e))
  /-- Taken: the user holds the added row, listening on the endpoint named, with its options. -/
  | taken (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed) (last : p.TcpTable) (asked) :
      ListenCalls named options before
        (.cons (.addTcp (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (one (.listen h minted named (.Ok ()) last asked))))
        (.Ok { listening := { row := some h, «local» := named, options } })

/-- The endpoint is read by `into` first. Then, whatever `net.listen_with(local, options)` answered, it made the
stack calls of one of the cases and nothing else, and they leave the network it left. -/
theorem listen_with {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {options : sockets.tcp.TcpOptions}
    {answer : SocketAnswer TcpListener ListenError}
    (ran : fictionet_net.net.Net.listen_with p.tcp p.udp p.link.mem p.ip.mem into n «local» options = ok (answer, n')) :
    ∃ named, into.into «local» = ok named ∧
      ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev), ListenCalls named options (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.listen_with at ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  refine ⟨named, converted, ?_⟩
  obtain ⟨⟨r, next⟩, added, ran⟩ := Counted.bind_ok_inv ran
  cases r with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨_, .full next added⟩
  | Ok h =>
    obtain ⟨_, _, _, _, row⟩ := add_tcp_taken p.storage.tcpEntries added
    simp only [socket_set_tcp_mut_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact ⟨_, .refusedOptions h row.tag next added e kept changed removed last remove⟩
    | Ok u =>
      obtain ⟨⟨r, tried⟩, asked, ran⟩ := Counted.bind_ok_inv ran
      cases r with
      | Err e =>
        obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨_, .refused h row.tag next added kept changed e tried asked removed last remove⟩
      | Ok u =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨_, .taken h row.tag next added kept changed tried asked⟩

end NetCalls
