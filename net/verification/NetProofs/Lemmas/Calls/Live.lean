import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.UdpRow
import StackProofs.Effect.AddTcp
import StackProofs.Effect.AddUdp
import StackProofs.Top.Glue.PollReturnsTrace

/-! # A network a program reached, from one stack call to the next

`Live` is what the stack proves of every state of its public trace. It holds after each call, and on it the
next call returns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {before after : p.State}

def Live (state : p.State) : Prop := ∃ m : PublicModel p, PublicReached p state m ∧ PublicTablesKept p state

theorem Reached.live (reached : Reached n) : ∃ dev : p.D, Live (stateOf n dev) := by
  obtain ⟨dev, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  exact ⟨dev, calls.tablesKept first (start.tablesKept first)⟩

theorem Live.step (live : Live before) (call : PublicCall p before after) : Live after := by
  obtain ⟨_, reached, kept⟩ := live
  obtain ⟨_, _, _, next⟩ := public_call_steps call reached
  exact ⟨_, next, reached.tablesKept kept call⟩

theorem Live.returns (live : Live before) (ask : PublicAsk p) (still : ask.movesFrames = false)
    (needs : ask.Needs before) : ask.Returns before := by
  obtain ⟨_, reached, kept⟩ := live
  exact reached.other_calls_return kept ask still needs

/-- An open that returned and left a live network, then gives the row back when it was refused, returns. -/
private theorem tcp_given_back {S : Type} {opened : Result (SocketAnswer S × NetOf p)} {h : sockets.TcpHandle}
    (minted : h.tag ≠ 0#u64) (returned : ∃ answer left, opened = ok (answer, left) ∧ Live (stateOf left dev)) :
    ∃ answer, (do
      let (answer, left) ← opened
      match answer with
      | .Ok socket => ok (.Ok socket, left)
      | .Err e => do
        let (_, ss) ← sockets.SocketSet.remove_tcp p.tcp p.udp left.sockets h
        ok (.Err e, withSockets left ss) : Result (SocketAnswer S × NetOf p)) = ok answer := by
  obtain ⟨answer, left, rfl, live⟩ := returned
  cases answer with
  | Ok socket => exact ⟨(.Ok socket, left), by rw [Std.bind_ok]; rfl⟩
  | Err e =>
    obtain ⟨gone, last, remove⟩ := live.returns (.removeTcp h minted) rfl trivial
    have remove : sockets.SocketSet.remove_tcp p.tcp p.udp left.sockets h = ok (gone, last) := remove
    refine ⟨(.Err e, withSockets left last), ?_⟩
    rw [Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [remove, Std.bind_ok]
    rfl

/-- What opens the new TCP socket returns on every live network, and leaves one: then the whole does. -/
theorem on_new_tcp_returns {S : Type} {opening : NetOf p → sockets.TcpHandle → sockets.tcp.TcpOptions →
      Result (SocketAnswer S × NetOf p)} (live : Live (stateOf n dev))
    (opens : ∀ (made : NetOf p) (h : sockets.TcpHandle) (options : sockets.tcp.TcpOptions), h.tag ≠ 0#u64 →
      made.iface = n.iface → Live (stateOf made dev) → ∃ answer left, opening made h options = ok (answer, left) ∧ Live (stateOf left dev)) :
    ∃ answer, onNewTcp n opening = ok answer := by
  obtain ⟨added, next, add⟩ := live.returns .addTcp rfl trivial
  have made : Live (stateOf (withSockets n next) dev) := live.step (.addTcp added next add)
  have add : sockets.SocketSet.add_tcp p.tcp p.udp n.sockets = ok (added, next) := add
  unfold onNewTcp
  rw [add, Std.bind_ok, Std.uncurry_apply_pair]
  cases added with
  | Err e => exact ⟨_, rfl⟩
  | Ok h =>
    have minted := StackEffect.add_tcp_tagged p.storage.tcpEntries add
    obtain ⟨settings, read⟩ := made.returns (.tcpOptions h minted) rfl trivial
    have read : sockets.tcp.TcpSockets.options p.tcp next.tcp h = ok settings := read
    dsimp only
    rw [read, Std.bind_ok]
    refine tcp_given_back (dev := dev) minted ?_
    cases settings with
    | Err e => exact ⟨_, _, rfl, made⟩
    | Ok settings =>
      obtain ⟨set, tcp, change⟩ := made.returns (.setTcpOptions h minted settings) rfl trivial
      have changed : Live (stateOf (withTcp (withSockets n next) tcp) dev) :=
        made.step (.setTcpOptions h minted settings set tcp change)
      have change : sockets.tcp.TcpSockets.set_options p.tcp next.tcp h settings = ok (set, tcp) := change
      dsimp only
      rw [change, Std.bind_ok, Std.uncurry_apply_pair]
      cases set with
      | Err e => exact ⟨_, _, rfl, changed⟩
      | Ok _ => exact opens _ h settings minted rfl changed

/-- The same for UDP: an open that returned and left a live network, then gives the row back when it was refused, returns. -/
private theorem udp_given_back {S : Type} {opened : Result (SocketAnswer S × NetOf p)} {h : sockets.UdpHandle}
    (minted : h.tag ≠ 0#u64) (returned : ∃ answer left, opened = ok (answer, left) ∧ Live (stateOf left dev)) :
    ∃ answer, (do
      let (answer, left) ← opened
      match answer with
      | .Ok socket => ok (.Ok socket, left)
      | .Err e => do
        let (_, ss) ← sockets.SocketSet.remove_udp p.tcp p.udp left.sockets h
        ok (.Err e, withSockets left ss) : Result (SocketAnswer S × NetOf p)) = ok answer := by
  obtain ⟨answer, left, rfl, live⟩ := returned
  cases answer with
  | Ok socket => exact ⟨(.Ok socket, left), by rw [Std.bind_ok]; rfl⟩
  | Err e =>
    obtain ⟨gone, last, remove⟩ := live.returns (.removeUdp h minted) rfl trivial
    have remove : sockets.SocketSet.remove_udp p.tcp p.udp left.sockets h = ok (gone, last) := remove
    refine ⟨(.Err e, withSockets left last), ?_⟩
    rw [Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [remove, Std.bind_ok]
    rfl

/-- The same for UDP, where the sockets are first told of the interface's addresses. -/
theorem on_new_udp_returns {S : Type} {opening : NetOf p → sockets.UdpHandle → Result (SocketAnswer S × NetOf p)}
    (addresses : AddressesSet p) (live : Live (stateOf n dev))
    (opens : ∀ (made : NetOf p) (h : sockets.UdpHandle), h.tag ≠ 0#u64 →
      Live (stateOf made dev) → ∃ answer left, opening made h = ok (answer, left) ∧ Live (stateOf left dev)) :
    ∃ answer, onNewUdp n opening = ok answer := by
  obtain ⟨synced, sync⟩ := live.returns .syncSockets rfl addresses
  have aware : Live (stateOf (withSockets n synced) dev) := live.step (.syncSockets synced sync)
  have sync : iface.InterfaceOf.sync_sockets p.tcp p.udp n.iface.core n.sockets = ok synced := sync
  obtain ⟨added, next, add⟩ := aware.returns .addUdp rfl trivial
  have made : Live (stateOf (withSockets n next) dev) := aware.step (.addUdp added next add)
  have add : sockets.SocketSet.add_udp p.tcp p.udp synced = ok (added, next) := add
  unfold onNewUdp
  rw [sync, Std.bind_ok, add, Std.bind_ok, Std.uncurry_apply_pair]
  cases added with
  | Err e => exact ⟨_, rfl⟩
  | Ok h =>
    obtain ⟨_, _, row⟩ := StackEffect.add_udp_new p.storage.udpEntries add
    have minted := row.tag
    obtain ⟨settings, read⟩ := made.returns (.udpOptions h minted) rfl trivial
    have read : sockets.udp_calls.UdpSockets.options p.udp next.udp h = ok settings := read
    dsimp only
    rw [read, Std.bind_ok]
    refine udp_given_back (dev := dev) minted ?_
    cases settings with
    | Err e => exact ⟨_, _, rfl, made⟩
    | Ok settings =>
      obtain ⟨set, udp, change⟩ := made.returns (.setUdpOptions h minted settings) rfl trivial
      have changed : Live (stateOf (withUdp (withSockets n next) udp) dev) :=
        made.step (.setUdpOptions h minted settings set udp change)
      have change : sockets.udp_calls.UdpSockets.set_options p.udp next.udp h settings = ok (set, udp) := change
      dsimp only
      rw [change, Std.bind_ok, Std.uncurry_apply_pair]
      cases set with
      | Err e => exact ⟨_, _, rfl, changed⟩
      | Ok _ => exact opens _ h minted changed

end NetAccept
