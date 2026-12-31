import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.InterfaceCore
import StackProofs.Effect.AddTcp
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TcpFits

/-! # The stack calls of `net.connect(remote, local, buffers, options)` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

/-- `net.connect(remote, local, buffers, options)` is these calls, whether or not they return. -/
theorem connect_eq (p : PublicProfile) {T S : Type} (toRemote : core.convert.Into T RemoteEnd)
    (toLocal : core.convert.Into S LocalEnd) (n : NetOf p) (remote : T) (from_ : S)
    (buffers : TcpBuffers) (options : TcpOptions) :
    nativeOpens.connect p toRemote toLocal n remote from_ buffers options = (do
      let remote ← toRemote.into remote
      let named ← toLocal.into from_
      onNewTcp .Full .InvalidOption n buffers options fun n h => match forStack named with
        | none => ok (.Err .Unaddressable, n)
        | some named => do
          let (answer, tcp, core) ← sockets.tcp_calls.TcpSockets.connect p.tcp p.link.mem p.ip.mem n.sockets.tcp h n.iface.core remote named
          ok (opened connectRefused { h } answer, { withTcp n tcp with iface := { core } })) := by
  unfold nativeOpens fictionet_net.net.Net.connect onNewTcp
  refine congrArg (Std.bind _) (funext fun to_ => congrArg (Std.bind _) (funext fun named => ?_))
  obtain ⟨fits, asked, whether⟩ := StackAccept.tcp_fits_spec buffers
  rw [asked, Std.bind_ok]
  by_cases misfit : StackAccept.TcpMisfit buffers
  · obtain rfl : fits = false := by simpa [misfit] using whether
    simp [misfit]
  obtain rfl : fits = true := whether.mpr misfit
  rw [ite_eq_right misfit, ite_eq_left rfl]
  congr 1
  funext ⟨added, next⟩
  cases added with
  | Err e => rfl
  | Ok h =>
    simp only [for_stack_eq, socket_set_tcp_mut_eq, tcp_view_set_options, tcp_view_connect, interface_core_mut_eq,
      Std.uncurry_apply_pair, Std.bind_ok]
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
  /-- No row is free that has memory for the buffers. -/
  | full (next : p.Sockets) (added) :
      ConnectCalls to_ named buffers options before
        (one (.addTcp buffers (.Err ()) next added))
        (.Err .Full)
  /-- The options are refused; `removeTcp` is called. -/
  | refusedOptions (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (e : sockets.tcp.OptionsError) (kept : p.TcpTable) (changed)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      ConnectCalls to_ named buffers options before
        (.cons (.addTcp buffers (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Err e) kept changed)
            (one (.removeTcp h minted removed last remove))))
        (.Err .InvalidOption)
  /-- The local port is given as 0; the stack is not asked, and `removeTcp` is called. -/
  | noPort (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed) (asks : forStack named = none)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      ConnectCalls to_ named buffers options before
        (.cons (.addTcp buffers (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (one (.removeTcp h minted removed last remove))))
        (.Err .Unaddressable)
  /-- The connect is refused; `removeTcp` is called. -/
  | refused (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed) (own : ListenEnd) (asks : forStack named = some own)
      (e : sockets.tcp.ConnectError) (tried : p.TcpTable) (nextIface : p.Iface) (asked)
      (removed : core.result.Result Unit sockets.InvalidHandle) (last : p.Sockets) (remove) :
      ConnectCalls to_ named buffers options before
        (.cons (.addTcp buffers (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (.cons (.connect h minted to_ own (.Err e) tried nextIface asked)
              (one (.removeTcp h minted removed last remove)))))
        (.Err (connectRefused e))
  /-- Taken: the user holds the added row, connecting. -/
  | taken (h : sockets.TcpHandle) (minted : h.tag ≠ 0#u64) (next : p.Sockets) (added)
      (kept : p.TcpTable) (changed) (own : ListenEnd) (asks : forStack named = some own)
      (last : p.TcpTable) (nextIface : p.Iface) (asked) :
      ConnectCalls to_ named buffers options before
        (.cons (.addTcp buffers (.Ok h) next added)
          (.cons (.setTcpOptions h minted options (.Ok ()) kept changed)
            (one (.connect h minted to_ own (.Ok ()) last nextIface asked))))
        (.Ok { h })

open Classical in
/-- The endpoints are read by `intoRemote` and `into` first. Buffers that no socket can have are refused, and the stack is not
asked. Else, whatever `net.connect(remote, local, buffers, options)` answered, it made the stack calls of one of the cases and
nothing else, and they leave the network it left. -/
theorem connect {p : PublicProfile} {T S : Type} {intoRemote : core.convert.Into T addresses.Endpoint}
    {into : core.convert.Into S LocalEnd} {remote : T} {«local» : S}
    {n n' : NetOf p} {dev : p.D} {buffers : TcpBuffers} {options : sockets.tcp.TcpOptions}
    {answer : SocketAnswer TcpStream ConnectError}
    (ran : fictionet_net.net.Net.connect p.tcp p.udp p.link.mem p.ip.mem intoRemote into n remote «local» buffers options =
      ok (answer, n')) :
    ∃ to_ named, intoRemote.into remote = ok to_ ∧ into.into «local» = ok named ∧
      if StackAccept.TcpMisfit buffers then answer = .Err .InvalidOption ∧ n' = n
      else ∃ calls : PublicTrace p (stateOf n dev) (stateOf n' dev),
        ConnectCalls to_ named buffers options (stateOf n dev) calls answer := by
  unfold fictionet_net.net.Net.connect at ran
  obtain ⟨to_, convertedRemote, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨named, converted, ran⟩ := Counted.bind_ok_inv ran
  refine ⟨to_, named, convertedRemote, converted, ?_⟩
  obtain ⟨fits, asked, whether⟩ := StackAccept.tcp_fits_spec buffers
  rw [asked, Std.bind_ok] at ran
  split
  · next misfit =>
    obtain rfl : fits = false := by simpa [misfit] using whether
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨rfl, rfl⟩
  next misfit =>
  obtain rfl : fits = true := whether.mpr misfit
  rw [ite_eq_left rfl] at ran
  obtain ⟨⟨r, next⟩, added, ran⟩ := Counted.bind_ok_inv ran
  cases r with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨_, .full (before := stateOf n dev) next added⟩
  | Ok h =>
    have ⟨tag, _⟩ := add_tcp_named p.storage.tcpEntries added
    simp only [for_stack_eq, socket_set_tcp_mut_eq, Std.uncurry, Std.bind_ok] at ran
    obtain ⟨⟨r, kept⟩, changed, ran⟩ := Counted.bind_ok_inv ran
    cases r with
    | Err e =>
      obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact ⟨_, .refusedOptions (before := stateOf n dev) h tag next added e kept changed removed last remove⟩
    | Ok u =>
      cases asks : forStack named with
      | none =>
        rw [asks] at ran
        obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        exact ⟨_, .noPort (before := stateOf n dev) h tag next added kept changed asks removed last remove⟩
      | some own =>
        simp only [asks, interface_core_mut_eq, Std.uncurry, Std.bind_ok] at ran
        obtain ⟨⟨r, tried, nextIface⟩, connected, ran⟩ := Counted.bind_ok_inv ran
        cases r with
        | Err e =>
          have done := fun removed last remove => ConnectCalls.refused (to_ := to_) (before := stateOf n dev) h tag
            next added kept changed own asks e tried nextIface connected removed last remove
          cases e <;>
          · obtain ⟨_, chosen, ran⟩ := Counted.bind_ok_inv ran
            cases Library.ok_inj chosen
            obtain ⟨⟨removed, last⟩, remove, ran⟩ := Counted.bind_ok_inv ran
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
            exact ⟨_, done removed last remove⟩
        | Ok u =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          have done := ConnectCalls.taken (to_ := to_) (before := stateOf n dev) h tag
            next added kept changed own asks tried nextIface connected
          exact ⟨_, done⟩

end NetCalls
