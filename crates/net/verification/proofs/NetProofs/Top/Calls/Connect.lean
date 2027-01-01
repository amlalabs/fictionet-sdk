import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.InterfaceCore
import StackProofs.Effect.AddTcp
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TcpFits
import StackProofs.Top.Glue.PollTcpFreshListens

/-! # The stack calls of `net.connect(remote, local, buffers, options)` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll StackAccept NetAccept

set_option autoImplicit false

namespace NetCalls

open Classical in
/-- What the code looks at before it asks for a row. -/
private theorem invalid_eq {R : Type} (buffers : TcpBuffers) (options : TcpOptions) (bad good : Result R) : (do
      let fits ← sockets.layout.tcp_fits buffers
      let hops ← sockets.tcp.TcpOptions.get_hop_limit options
      let zero ← (match hops with
        | none => ok false
        | some i => match i with
          | 0#uscalar => ok true
          | _ => ok false : Result Bool)
      if (¬ fits) || zero then bad else good) = if TcpMisfit buffers ∨ NoHops options then bad else good := by
  obtain ⟨fits, asked, whether⟩ := StackAccept.tcp_fits_spec buffers
  rw [asked, Std.bind_ok]
  unfold sockets.tcp.TcpOptions.get_hop_limit
  rw [Std.bind_ok]
  rcases hops : options.hop_limit with _ | i
  · grind [Std.bind_ok, NoHops]
  · by_cases zero : i = 0#u8 <;> grind [Std.bind_ok, NoHops]

open Classical in
/-- `net.connect(remote, local, buffers, options)` is these calls, whether or not they return. -/
theorem connect_eq (p : PublicProfile) {T S : Type} (toRemote : core.convert.Into T RemoteEnd)
    (toLocal : core.convert.Into S LocalEnd) (n : NetOf p) (remote : T) (from_ : S)
    (buffers : TcpBuffers) (options : TcpOptions) :
    nativeOpens.connect p toRemote toLocal n remote from_ buffers options = (do
      let remote ← toRemote.into remote
      let named ← toLocal.into from_
      onNewTcp .Full .InvalidOption .Unaddressable n named buffers options fun n own h => do
        let (answer, tcp, core) ← sockets.tcp_calls.TcpSockets.connect p.tcp p.link.mem p.ip.mem n.sockets.tcp h n.iface.core remote own
        ok (opened connectRefused { h } answer, { withTcp n tcp with iface := { core } })) := by
  unfold nativeOpens fictionet_net.net.Net.connect onNewTcp
  refine congrArg (Std.bind _) (funext fun to_ => congrArg (Std.bind _) (funext fun named => ?_))
  refine (invalid_eq buffers options _ _).trans ?_
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  rw [for_stack_eq, Std.bind_ok]
  cases forStack named with
  | none => rfl
  | some own =>
  refine congrArg (Std.bind _) (funext fun ⟨added, next⟩ => ?_)
  cases added with
  | Err e => rfl
  | Ok h =>
    simp only [socket_set_tcp_mut_eq, tcp_view_set_options, tcp_view_connect, interface_core_mut_eq,
      Std.uncurry_apply_pair, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext ⟨_, kept⟩
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext ⟨answer, last, core⟩
    cases answer with
    | Err e => cases e <;> simp only [Std.uncurry_apply_pair, Std.bind_ok] <;> rfl
    | Ok u => simp only [Std.uncurry_apply_pair, Std.bind_ok]; rfl

/-- The stack calls of `net.connect(remote, local, buffers, options)`, in order, and the user's answer: one case for
each path the code takes. `to_` and `named` are the ends the user named, and `own` is the local one as the stack gets
it. `h` is the row `addTcp` gave, and its tag is not 0 (`minted`). A refused row is given to `removeTcp`, whose answer
(`removed`) the code does not read. -/
inductive ConnectCalls {p : PublicProfile} (to_ : addresses.Endpoint)
    (named : LocalEnd) (buffers : TcpBuffers) (options : sockets.tcp.TcpOptions)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      SocketAnswer TcpStream ConnectError → Prop
  /-- No socket can have these buffers, or the hop limit is 0; the stack is not asked. -/
  | invalid (why : TcpMisfit buffers ∨ NoHops options) :
      ConnectCalls to_ named buffers options before (.nil before) (.Err .InvalidOption)
  /-- The local port is given as 0; the stack is not asked. -/
  | noPort (asks : forStack named = none) (valid : ¬ (TcpMisfit buffers ∨ NoHops options)) :
      ConnectCalls to_ named buffers options before (.nil before) (.Err .Unaddressable)
  /-- No row is free that has memory for the buffers. -/
  | full (next : p.Sockets) (added) (own : ListenEnd) (asks : forStack named = some own)
      (valid : ¬ (TcpMisfit buffers ∨ NoHops options)) :
      ConnectCalls to_ named buffers options before
        (one (.addTcp buffers (.Err ()) next added))
        (.Err .Full)
  /-- The connect is refused; `removeTcp` is called. -/
  | refused (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed) (own : ListenEnd) (asks : forStack named = some own)
      (e : sockets.tcp.ConnectError) (tried : p.TcpTable) (nextIface : p.Iface) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove)
      (valid : ¬ (TcpMisfit buffers ∨ NoHops options)) :
      ConnectCalls to_ named buffers options before
        (.cons (.addTcp buffers (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (.cons (.connect h minted to_ own (.Err e) tried nextIface asked)
              (one (.removeTcp h minted removed last remove)))))
        (.Err (connectRefused e))
  /-- Taken: the user holds the added row, connecting. -/
  | taken (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed) (own : ListenEnd) (asks : forStack named = some own)
      (last : p.TcpTable) (nextIface : p.Iface) (asked) (valid : ¬ (TcpMisfit buffers ∨ NoHops options)) :
      ConnectCalls to_ named buffers options before
        (.cons (.addTcp buffers (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (one (.connect h minted to_ own (.Ok ()) last nextIface asked))))
        (.Ok { h })

/-- The endpoints are read by `intoRemote` and `into` first. Then, whatever `net.connect(remote, local, buffers, options)`
answered, it made the stack calls of one of the cases and nothing else, and they leave the network it left. -/
theorem connect {p : PublicProfile} {T S : Type} {intoRemote : core.convert.Into T addresses.Endpoint}
    {into : core.convert.Into S LocalEnd} {remote : T} {«local» : S}
    {n n' : NetOf p} {dev : p.D} {buffers : TcpBuffers} {options : sockets.tcp.TcpOptions}
    {answer : SocketAnswer TcpStream ConnectError}
    (ran : fictionet_net.net.Net.connect p.tcp p.udp p.link.mem p.ip.mem intoRemote into n remote «local» buffers options =
      ok (answer, n')) :
    ∃ to_ named, intoRemote.into remote = ok to_ ∧ into.into «local» = ok named ∧
      ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev),
        ConnectCalls to_ named buffers options (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.connect at ran
  obtain ⟨to_, convertedRemote, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  refine ⟨to_, named, convertedRemote, converted, ?_⟩
  replace ran := (invalid_eq buffers options _ _).symm.trans ran
  split at ran
  · next why =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨_, .invalid why⟩
  next valid =>
  rw [for_stack_eq, Std.bind_ok] at ran
  cases asks : forStack named with
  | none =>
    rw [asks] at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨_, .noPort asks valid⟩
  | some own =>
  rw [asks] at ran
  obtain ⟨⟨r, next⟩, added, ran⟩ := Counted.bind_ok_inv ran
  cases r with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨_, .full (before := stateOf n dev) next added own asks valid⟩
  | Ok h =>
    have ⟨tag, _⟩ := add_tcp_named p.storage.tcpEntries added
    simp only [socket_set_tcp_mut_eq, interface_core_mut_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    obtain rfl := tcp_set_options_on_fresh p.storage.tcpEntries (fun zero => valid (.inr zero)) added
      (tcp_view_set_options _ ▸ changed)
    obtain ⟨⟨r, tried, nextIface⟩, connected, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      have done := fun removed last remove => ConnectCalls.refused (to_ := to_) (before := stateOf n dev) h tag
        next added kept changed own asks e tried nextIface connected removed last remove valid
      cases e <;>
      · obtain ⟨_, chosen, ran⟩ := Counted.bind_ok_inv ran
        cases Library.ok_inj chosen
        obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨_, done removed last remove⟩
    | Ok u =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      have done := ConnectCalls.taken (to_ := to_) (before := stateOf n dev) h tag
        next added kept changed own asks tried nextIface connected valid
      exact ⟨_, done⟩

end NetCalls
