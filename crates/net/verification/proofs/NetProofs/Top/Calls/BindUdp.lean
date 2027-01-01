import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.InterfaceCore
import NetProofs.Lemmas.Calls.UdpRow
import StackProofs.Effect.AddUdp
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.UdpFits

/-! # The stack calls of `net.bind_udp(local, buffers, options)` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll StackAccept NetAccept

set_option autoImplicit false

namespace NetCalls

open Classical in
/-- What the code looks at before it asks for a row. -/
private theorem invalid_eq {R : Type} (buffers : UdpBuffers) (options : UdpOptions) (bad good : Result R) : (do
      let sizes ← sockets.layout.queue_sizes buffers
      let fits ← fictionet_layer_udp.memory.QueueSizes.fit sizes
      let hops ← sockets.udp.UdpOptions.get_hop_limit options
      let zero ← (match hops with
        | none => ok false
        | some i => match i with
          | 0#uscalar => ok true
          | _ => ok false : Result Bool)
      if (¬ fits) || zero then bad else good) =
        if ¬ UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8 then bad else good := by
  obtain ⟨fits, asked, whether⟩ := udp_fits_spec buffers
  rw [← Std.bind_assoc, asked, Std.bind_ok]
  unfold sockets.udp.UdpOptions.get_hop_limit
  rw [Std.bind_ok]
  rcases options.hop_limit with _ | i
  · grind [Std.bind_ok]
  · by_cases zero : i = 0#u8 <;> grind [Std.bind_ok]

open Classical in
/-- `net.bind_udp(local, buffers, options)` is these calls, whether or not they return. -/
theorem bind_udp_eq (p : PublicProfile) {T : Type} (into : core.convert.Into T LocalEnd) (n : NetOf p) (at_ : T)
    (buffers : UdpBuffers) (options : UdpOptions) : nativeOpens.bindUdp p into n at_ buffers options = (do
      let named ← into.into at_
      onNewUdp .Full .InvalidOption .Unaddressable n named buffers options fun n own h => do
        let (answer, ss) ← iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp n.iface.core n.sockets h own
        ok (opened bindRefused { h } answer, withSockets n ss)) := by
  unfold nativeOpens fictionet_net.net.Net.bind_udp onNewUdp
  refine congrArg (Std.bind _) (funext fun named => ?_)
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
    simp only [socket_set_udp_mut_eq, udp_view_set_options, interface_core_eq, Std.uncurry_apply_pair, Std.bind_ok,
      Std.bind_assoc]
    congr 1
    funext ⟨_, kept⟩
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext ⟨answer, last⟩
    cases answer with
    | Err e => cases e <;> simp only [Std.uncurry_apply_pair, Std.bind_ok] <;> rfl
    | Ok u => simp only [Std.uncurry_apply_pair, Std.bind_ok]; rfl

/-- A new socket takes all options but a hop limit of 0. -/
private theorem options_taken {p : PublicProfile} {ss next : p.Sockets} {h : sockets.UdpHandle} {buffers : UdpBuffers}
    {options : UdpOptions} {answer} {kept : p.UdpTable} (hops : options.hop_limit ≠ some 0#u8)
    (added : sockets.SocketSet.add_udp p.tcp p.udp ss buffers = ok (.Ok h, next))
    (changed : sockets.udp_calls.UdpSockets.set_options p.udp next.udp h options = ok (answer, kept)) : answer = .Ok () := by
  obtain ⟨_, _, row⟩ := add_udp_new p.storage.udpEntries added
  cases (udp_set_options_of_run p.storage.udpEntries changed).1 with
  | stale gone => cases Library.ok_inj (gone.symm.trans (udp_row_found row.left row.now rfl))
  | zeroHop _ _ zero => exact absurd zero hops
  | set => rfl

/-- The stack calls of `net.bind_udp(local, buffers, options)`, in order, and the user's answer: one case for each
path the code takes. `named` is the end the user named, and `own` is that end as the stack gets it. `h` is the row
`addUdp` gave, and its tag is not 0 (`minted`). A refused row is given to `removeUdp`, whose answer (`removed`) the code
does not read. -/
inductive BindUdpCalls {p : PublicProfile} (named : LocalEnd) (buffers : UdpBuffers)
    (options : sockets.udp.UdpOptions) (fromNew : MadeByNew options.ip_options)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      SocketAnswer BoundSocket BindError → Prop
  /-- No socket can have these buffers, or the hop limit is 0; the stack is not asked. -/
  | invalid (why : ¬ UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8) :
      BindUdpCalls named buffers options fromNew before (.nil before) (.Err .InvalidOption)
  /-- The port is given as 0; the stack is not asked. -/
  | noPort (asks : forStack named = none) (valid : ¬ (¬ UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8)) :
      BindUdpCalls named buffers options fromNew before (.nil before) (.Err .Unaddressable)
  /-- No row is free that has memory for the buffers. -/
  | full (next : p.Sockets) (added) (own : ListenEnd) (asks : forStack named = some own)
      (valid : ¬ (¬ UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8)) :
      BindUdpCalls named buffers options fromNew before (one (.addUdp buffers (.Err ()) next added)) (.Err .Full)
  /-- The bind is refused; `removeUdp` is called. -/
  | refused (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.UdpTable) (changed) (own : ListenEnd) (asks : forStack named = some own)
      (e : sockets.udp.BindError) (tried : p.Sockets) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove)
      (valid : ¬ (¬ UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8)) :
      BindUdpCalls named buffers options fromNew before
        (.cons (.addUdp buffers (.Ok h) next added)
          (.cons (.setUdpOptions h minted options fromNew (.Ok ()) kept changed)
            (.cons (.bindUdp h minted own (.Err e) tried asked)
              (one (.removeUdp h minted removed last remove)))))
        (.Err (bindRefused e))
  /-- Taken: the user holds the added row, bound to the endpoint named. -/
  | taken (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.UdpTable) (changed) (own : ListenEnd) (asks : forStack named = some own)
      (last : p.Sockets) (asked) (valid : ¬ (¬ UdpBuffersFit buffers ∨ options.hop_limit = some 0#u8)) :
      BindUdpCalls named buffers options fromNew before
        (.cons (.addUdp buffers (.Ok h) next added)
          (.cons (.setUdpOptions h minted options fromNew (.Ok ()) kept changed)
            (one (.bindUdp h minted own (.Ok ()) last asked))))
        (.Ok { h })

/-- The endpoint is read by `into` first. Then, whatever `net.bind_udp(local, buffers, options)` answered, it made the stack
calls of one of the cases and nothing else, and they leave the network it left. -/
theorem bind_udp {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {buffers : UdpBuffers} {options : sockets.udp.UdpOptions}
    {answer : SocketAnswer BoundSocket BindError} (fromNew : MadeByNew options.ip_options)
    (ran : fictionet_net.net.Net.bind_udp p.tcp p.udp p.link.mem p.ip.mem into n «local» buffers options = ok (answer, n')) :
    ∃ named, into.into «local» = ok named ∧
      ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev),
        BindUdpCalls named buffers options fromNew (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.bind_udp at ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  refine ⟨named, converted, ?_⟩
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
    exact ⟨_, .full next added own asks valid⟩
  | Ok h =>
    obtain ⟨_, _, row⟩ := add_udp_new p.storage.udpEntries added
    simp only [socket_set_udp_mut_eq, interface_core_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    obtain rfl := options_taken (fun zero => valid (.inr zero)) added (udp_view_set_options _ ▸ changed)
    obtain ⟨⟨r, tried⟩, asked, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      have done := fun removed last remove => BindUdpCalls.refused (fromNew := fromNew) (before := stateOf n dev) h row.tag
        next added kept changed own asks e tried asked removed last remove valid
      cases e <;>
      · obtain ⟨_, chosen, ran⟩ := Counted.bind_ok_inv ran
        cases Library.ok_inj chosen
        obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨_, done removed last remove⟩
    | Ok u =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      have done := BindUdpCalls.taken (fromNew := fromNew) (before := stateOf n dev) h row.tag next added kept changed own asks tried asked valid
      exact ⟨_, done⟩

end NetCalls
