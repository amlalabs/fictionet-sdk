import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.InterfaceCore
import StackProofs.Effect.AddUdp
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.UdpFits

/-! # The stack calls of `net.bind_udp(local, buffers, options)` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

/-- `net.bind_udp(local, buffers, options)` is these calls, whether or not they return. -/
theorem bind_udp_eq (p : PublicProfile) {T : Type} (into : core.convert.Into T LocalEnd) (n : NetOf p) (at_ : T)
    (buffers : UdpBuffers) (options : UdpOptions) : nativeOpens.bindUdp p into n at_ buffers options = (do
      let named ← into.into at_
      onNewUdp .Full .InvalidOption n buffers options fun n h => match forStack named with
        | none => ok (.Err .Unaddressable, n)
        | some named => do
          let (answer, ss) ← iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp n.iface.core n.sockets h named
          ok (opened bindRefused { h } answer, withSockets n ss)) := by
  unfold nativeOpens fictionet_net.net.Net.bind_udp onNewUdp
  refine congrArg (Std.bind _) (funext fun named => ?_)
  obtain ⟨fits, asked, whether⟩ := StackAccept.udp_fits_spec buffers
  rw [← Std.bind_assoc, asked, Std.bind_ok]
  by_cases fit : StackAccept.UdpBuffersFit buffers
  swap
  · obtain rfl : fits = false := by simpa [fit] using whether
    simp [fit]
  obtain rfl : fits = true := whether.mpr fit
  rw [ite_eq_right (not_not.mpr fit), ite_eq_left rfl]
  congr 1
  funext ⟨added, next⟩
  cases added with
  | Err e => rfl
  | Ok h =>
    simp only [for_stack_eq, socket_set_udp_mut_eq, udp_view_set_options, interface_core_eq, Std.uncurry_apply_pair,
      Std.bind_ok]
    congr 1
    funext ⟨set, kept⟩
    cases set with
    | Err e => simp only [Std.uncurry_apply_pair, Std.bind_ok]; rfl
    | Ok u =>
      cases forStack named with
      | none => simp only [Std.uncurry_apply_pair, Std.bind_ok]; rfl
      | some own =>
        simp only [Std.bind_assoc, Std.uncurry_apply_pair]
        congr 1
        funext ⟨answer, last⟩
        cases answer with
        | Err e => cases e <;> simp only [Std.uncurry_apply_pair, Std.bind_ok] <;> rfl
        | Ok u => simp only [Std.uncurry_apply_pair, Std.bind_ok]; rfl

/-- The stack calls of `net.bind_udp(local, buffers, options)`, in order, and the user's answer: one case for each
path the code takes. `named` is the end the user named, and `own` is that end as the stack gets it. `h` is the row
`addUdp` gave, and its tag is not 0 (`minted`). A refused row is given to `removeUdp`, whose answer (`removed`) the code
does not read. -/
inductive BindUdpCalls {p : PublicProfile} (named : LocalEnd) (buffers : UdpBuffers)
    (options : sockets.udp.UdpOptions) (fromNew : MadeByNew options.ip_options)
    (before : p.State) : {after : p.State} → PublicTrace p before after →
      SocketAnswer BoundSocket BindError → Prop
  /-- No row is free that has memory for the buffers. -/
  | full (next : p.Sockets) (added) :
      BindUdpCalls named buffers options fromNew before (one (.addUdp buffers (.Err ()) next added)) (.Err .Full)
  /-- The options are refused; `removeUdp` is called. -/
  | refusedOptions (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (e : sockets.udp.UdpOptionsError) (kept : p.UdpTable) (changed)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      BindUdpCalls named buffers options fromNew before
        (.cons (.addUdp buffers (.Ok h) next added)
          (.cons (.setUdpOptions h minted options fromNew (.Err e) kept changed)
            (one (.removeUdp h minted removed last remove))))
        (.Err .InvalidOption)
  /-- The port is given as 0; the stack is not asked, and `removeUdp` is called. -/
  | noPort (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.UdpTable) (changed) (asks : forStack named = none)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      BindUdpCalls named buffers options fromNew before
        (.cons (.addUdp buffers (.Ok h) next added)
          (.cons (.setUdpOptions h minted options fromNew (.Ok ()) kept changed)
            (one (.removeUdp h minted removed last remove))))
        (.Err .Unaddressable)
  /-- The bind is refused; `removeUdp` is called. -/
  | refused (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.UdpTable) (changed) (own : ListenEnd) (asks : forStack named = some own)
      (e : sockets.udp.BindError) (tried : p.Sockets) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      BindUdpCalls named buffers options fromNew before
        (.cons (.addUdp buffers (.Ok h) next added)
          (.cons (.setUdpOptions h minted options fromNew (.Ok ()) kept changed)
            (.cons (.bindUdp h minted own (.Err e) tried asked)
              (one (.removeUdp h minted removed last remove)))))
        (.Err (bindRefused e))
  /-- Taken: the user holds the added row, bound to the endpoint named. -/
  | taken (h : sockets.UdpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.UdpTable) (changed) (own : ListenEnd) (asks : forStack named = some own)
      (last : p.Sockets) (asked) :
      BindUdpCalls named buffers options fromNew before
        (.cons (.addUdp buffers (.Ok h) next added)
          (.cons (.setUdpOptions h minted options fromNew (.Ok ()) kept changed)
            (one (.bindUdp h minted own (.Ok ()) last asked))))
        (.Ok { h })

open Classical in
/-- The endpoint is read by `into` first. Buffers that no socket can have are refused, and the stack is not asked. Else,
whatever `net.bind_udp(local, buffers, options)` answered, it made the stack calls of one of the cases and nothing else, and
they leave the network it left. -/
theorem bind_udp {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd}
    {«local» : T} {n n' : NetOf p} {dev : p.D} {buffers : UdpBuffers} {options : sockets.udp.UdpOptions}
    {answer : SocketAnswer BoundSocket BindError} (fromNew : MadeByNew options.ip_options)
    (ran : fictionet_net.net.Net.bind_udp p.tcp p.udp p.link.mem p.ip.mem into n «local» buffers options = ok (answer, n')) :
    ∃ named, into.into «local» = ok named ∧
      if ¬ StackAccept.UdpBuffersFit buffers then answer = .Err .InvalidOption ∧ n' = n
      else ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev),
        BindUdpCalls named buffers options fromNew (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.bind_udp at ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  refine ⟨named, converted, ?_⟩
  obtain ⟨fits, asked, whether⟩ := StackAccept.udp_fits_spec buffers
  rw [← Std.bind_assoc, asked, Std.bind_ok] at ran
  split
  · next misfit =>
    obtain rfl : fits = false := by simpa [misfit] using whether
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨rfl, rfl⟩
  next fit =>
  obtain rfl : fits = true := whether.mpr (not_not.mp fit)
  rw [ite_eq_left rfl] at ran
  obtain ⟨⟨r, next⟩, added, ran⟩ := Counted.bind_ok_inv ran
  cases r with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨_, .full next added⟩
  | Ok h =>
    obtain ⟨_, _, row⟩ := add_udp_new p.storage.udpEntries added
    simp only [for_stack_eq, socket_set_udp_mut_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact ⟨_, .refusedOptions h row.tag next added e kept changed removed last remove⟩
    | Ok u =>
      cases asks : forStack named with
      | none =>
        rw [asks] at ran
        obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨_, .noPort h row.tag next added kept changed asks removed last remove⟩
      | some own =>
        simp only [asks, interface_core_eq, Std.bind_ok] at ran
        obtain ⟨⟨r, tried⟩, asked, ran⟩ := Counted.bind_ok_inv ran
        cases r with
        | Err e =>
          have done := fun removed last remove => BindUdpCalls.refused (fromNew := fromNew) (before := stateOf n dev) h row.tag
            next added kept changed own asks e tried asked removed last remove
          cases e <;>
          · obtain ⟨_, chosen, ran⟩ := Counted.bind_ok_inv ran
            cases Library.ok_inj chosen
            obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
            exact ⟨_, done removed last remove⟩
        | Ok u =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          exact ⟨_, .taken h row.tag next added kept changed own asks tried asked⟩

end NetCalls
